"""Build the certificate and inspect the 401 Lean axiom reports. Python 3.10+."""
import concurrent.futures
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = {"Automaticity.Line." + n for n in (
    "theorem_one", "theorem_one_textbook", "obstruction_F", "theorem_two",
    "not_quasi_automatic_F")}
MAIN.add("SemanticAudit.noTextbookOnInterval")


def audit(path):
    proc = subprocess.run(["lean", str(path)], stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    if proc.returncode or re.search(r"warning:|error:|sorryAx", proc.stdout):
        sys.stdout.write(proc.stdout)
        raise SystemExit(f"Lean reported a diagnostic in {path}")
    reports = REPORT.findall(proc.stdout)
    expected = re.findall(r"^#print axioms (\S+)", path.read_text(encoding="utf-8"), re.M)
    if len(reports) != len(expected):
        raise SystemExit(f"Wrong number of reports in {path}")
    names = set()
    for name, axioms in reports:
        extra = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"{name} uses unexpected axioms {extra}")
        names.add(name)
    if len(names) != len(reports):
        raise SystemExit(f"Duplicate report in {path}")
    return proc.stdout, names


def run_audits():
    paths = sorted(Path(".").glob("*Audit.lean"))
    found = set()
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        for output, names in pool.map(audit, paths):
            sys.stdout.write(output)
            if found.intersection(names):
                raise SystemExit("Repeated audit declaration")
            found.update(names)
    if len(paths) != 12 or len(found) != 401 or not MAIN <= found:
        raise SystemExit("Incomplete audit")
    print("Passed 12 audits covering 401 declarations, including both theorems.")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    if sys.argv[1:] == ["--inside-lake"]:
        run_audits()
    else:
        os.environ.pop("LEAN_PATH", None)
        for row in Path("SHA256SUMS").read_text(encoding="utf-8").splitlines():
            expected, path = row.split("  ", 1)
            if sha256(Path(path).read_bytes()).hexdigest() != expected:
                raise SystemExit(f"Checksum mismatch for {path}")
        print("Source checksums passed.", flush=True)
        subprocess.run(["lake", "build", "+Nonautomaticity", "+Departure",
                        "+FixerDerivative", "+LeanSmoke", "+PaperLibSmoke"], check=True)
        subprocess.run(["lake", "env", sys.executable, "verify.py", "--inside-lake"], check=True)
