#!/bin/sh
# Rebuild and audit both theorems using the private Mac environment.
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
localbuild=$(CDPATH= cd -- "$src/../LocalBuild" && pwd -P)
build="$localbuild/.lake/build/automaticity-audit-mac"
mode=${1:---full}
case "$mode" in
  --full|--reuse-baseline) ;;
  *) echo "Usage: $0 [--full|--reuse-baseline]" >&2; exit 2 ;;
esac
overlay="$localbuild/.lake/build/automaticity-merged-a10"
cd "$src"
shasum -a 256 -c A9_SHA256.txt
./verify-a9.sh "$mode"
export PATH="$HOME/.elan/bin:$PATH"
cd "$localbuild"
lake env python3 "$src/prepare-a10-overlay.py" \
  PaperLib.Computability.Automata.KleeneClosure \
  PaperLib.GroupTheory.GeometricGroupTheory.Biautomatic
test -r "$overlay/PaperLib/Computability/Automata/KleeneClosure.olean"
test -r "$overlay/PaperLib/GroupTheory/GeometricGroupTheory/Biautomatic.olean"
lake env /bin/sh -eu -c '
  src=$1; build=$2; overlay=$3
  cd "$build"
  export LEAN_PATH="$build:$overlay:$LEAN_PATH"
  for m in LeanSmoke PaperLibSmoke; do
    echo "Smoke test $m"
    cp "$src/$m.lean" .
    lean -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  done
  for m in RegularCoding TwoTapes FiniteNames LexSelector MultiplierCoding MultiplierBounds AutomaticBridge Endmarkers AsyncMachines SyncMachines TextbookAutomaticity Nonautomaticity; do
    echo "Checking $m"
    cp "$src/$m.lean" .
    lean -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
    test ! -s "$m.log" || { cat "$m.log"; exit 1; }
  done
  cp "$src/A10Audit.lean" .
  lean A10Audit.lean > A10Audit.txt 2>&1 || { cat A10Audit.txt; exit 1; }
' sh "$src" "$build" "$overlay"
cd "$src"
shasum -a 256 -c A10_SHA256.txt
python3 - "$build" <<'PY'
from pathlib import Path
import re, sys
build = Path(sys.argv[1])
files = [Path(row.split('  ',1)[1]) for row in Path('A10_SHA256.txt').read_text().splitlines()]
for path in files:
    if path.suffix == '.lean' and path.read_bytes() != (build / path).read_bytes():
        raise SystemExit(f'Source changed during compilation: {path}')
modules = 'RegularCoding TwoTapes FiniteNames LexSelector MultiplierCoding MultiplierBounds AutomaticBridge Endmarkers AsyncMachines SyncMachines TextbookAutomaticity Nonautomaticity'.split()
# Nonautomaticity now has declarations in both the project and audit namespaces.
expected = {'ThompsonGroupVn.thompsonFnEquivIntervalSubgroup'}
decl = re.compile(r'^(?:@\[.*?\] )?(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure|inductive) ([\w.₀-₉]+)')
for mod in modules:
    namespace = None
    for line in Path(mod+'.lean').read_text().splitlines():
        if line.startswith('namespace '):
            namespace = line.split()[1]
        m = decl.match(line)
        if m:
            if namespace is None:
                raise SystemExit(f'Unexpected global declaration in {mod}: {line}')
            expected.add(namespace+'.'+m.group(1))
required = {'Automaticity.Line.'+n for n in ('not_quasi_automatic_F','not_asynchronously_automatic_F',
            'not_automatic_F','theorem_one','theorem_one_textbook')}
required.update('SemanticAudit.'+n for n in ('sorted_iff','textbook_iff','control_group',
                'noTextbookOnTrees','noTextbookOnInterval','noTestOnTrees','noTestOnInterval'))
if not required <= expected:
    raise SystemExit('Missing A10 declarations: '+str(required-expected))
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for smoke in ('LeanSmoke','PaperLibSmoke'):
    log = (build/(smoke+'.log')).read_text()
    if any(msg in log for msg in ['sorryAx','error:', 'warning:']):
        raise SystemExit(f'{smoke}: unexpected diagnostic or placeholder')
content = (build/'A10Audit.txt').read_text()
reports = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", content, re.M)
if len(reports) != len(expected) or {n for n,_ in reports} != expected:
    raise SystemExit(f'A10Audit: expected exactly {len(expected)} declaration reports, got {len(reports)}')
for theorem, axioms in reports:
    unexpected = {a.strip() for a in axioms.split(',') if a.strip()} - allowed
    if unexpected:
        raise SystemExit(f'{theorem}: unexpected axioms {unexpected}')
if any(msg in content for msg in ['sorryAx', 'error:', 'warning:']):
    raise SystemExit('A10Audit: unexpected diagnostic or placeholder')
print(f'A10Audit: {len(reports)} reports, including the textbook equivalence and both models of F. Allowed axioms only.')
print('A10 certification passed. Logs:',build)
PY
