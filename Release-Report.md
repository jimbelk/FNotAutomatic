# Nonautomaticity release review

Prepared 21 December 2026. Each distribution is a separate repository root. Keep this report and the historical Evidence directory outside both repositories. Nothing has been pushed. The original certified directory was read only.

## Publication decision

**Apache License 2.0 approved on 22 December 2026.** Both releases include the full license text, separate upstream licenses and attribution. The licensing update changed only LICENSE.md, README.md, THIRD_PARTY_NOTICES.md and SHA256SUMS. The PowerShell tests use the preceding documentation snapshot with identical Lean sources, build configuration and verification code. Confirm the final title, author credits and preprint link before announcing the release.

## Two distributions

| Component | Files | Source bytes | [Standalone](Nonautomaticity-Standalone/README.md) | [Google](Nonautomaticity-Google/README.md) |
| --- | ---: | ---: | --- | --- |
| A10 paper and checks | 76 | 296,215 | Bundled | Bundled |
| FReal | 13 | 63,506 | Bundled | Bundled |
| PaperLib | 20 | 979,531 | Bundled | External |
| TauCeti | 53 | 461,545 | Bundled | External |

Standalone is the smaller dependency download. It requires Mathlib directly and locks eight ordinary transitive packages. The Google variant fetches FormalPapers, including its Mathlib, TauCeti and Cslib dependencies. No Cslib source was reached in the import closure. Both variants terminate the scan at 148 distinct Mathlib imports.

- Standalone [inventory](Nonautomaticity-Standalone/inventory.json) and [checksums](Nonautomaticity-Standalone/SHA256SUMS)
- Google [inventory](Nonautomaticity-Google/inventory.json) and [checksums](Nonautomaticity-Google/SHA256SUMS)

## Evidence

The A10 manifest matched all 89 original entries. Both distributions contain all 76 Lean files verbatim, including 60 modules reachable from Nonautomaticity, two more used by the audits, 12 audit files and two smoke tests. The shared FReal files agree byte for byte with the archived Windows build. There is no separate FReal digest in the Mac certificate. All 73 selected upstream files were checked against Git objects. The only local differences were Windows line endings. The distributions use the canonical Git content.

The independent import and file scan found no unresolved or duplicate modules, case errors, private path dependencies, unregistered Lean files, binary artifacts, or required extra resources. Both Lake-generated manifests match the certified revisions. The [original checkpoint](Evidence/A10_CHECKPOINT.md) records a separate Mac kernel replay for the 12 final proof modules. Its raw replay logs were not supplied. The release tests below are separate from that historical replay.

## Release tests

Windows x86-64, Lean 4.36.0, Lake 5.0.0-src+611c117 and Python 3.13.15. FormalPapers at 4573418837ba257bb7b870b5536c64527b803642, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and TauCeti at d91980bdc255e6e50506be147ad9bcb88eb9fcc0.

Each temporary test directory used a separate checkout of the pinned packages and a separate copy of the Mathlib dependency cache. The Google test used a sparse checkout of PaperLib, scripts and the repository root. Neither test uses external FReal or existing proof outputs. Public network fetching was not tested. To generate the locks and check the sources, the commands from each test root were

```powershell
$env:LEAN_PATH = $null
$env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
$env:LEAN_NUM_THREADS = '3'
lake --no-cache update
python verify.py
```

The verifier runs `lake build +Nonautomaticity +Departure +FixerDerivative +LeanSmoke +PaperLibSmoke` and `lake env python verify.py --inside-lake` using the active Python executable. New users should keep the supplied lockfile and follow the README.

## PowerShell results

Mon Dec 21 20:59:30 2026

- Standalone — Build and 401 axiom reports passed.
- Google — Verification did not complete successfully. Check the log.

## Google retry

Tue Dec 22 10:37:27 2026

- Google — Build and 401 axiom reports passed.

## Final verification (22 December 2026)

Both distributions passed: standalone (6,775 Lake jobs) and Google-dependent (6,777 Lake jobs). Each log contains 401 distinct axiom reports, using only propext, Classical.choice and Quot.sound, with no errors. Each build reported 82 module-system import warnings. These are compatibility warnings from importing modules into the existing source convention and did not prevent compilation or the audits.

The Google retry succeeded after restoring the missing Git metadata in the temporary dependency checkouts. The pinned dependency revisions and distributed sources were unchanged.

All final distribution checksums match. Compared with the tested snapshots, only LICENSE.md, README.md and THIRD_PARTY_NOTICES.md have changed, together with the regenerated checksum manifests. Both builds therefore verify the exact released Lean sources and Lake configuration. Public network fetching remains untested. Apache-2.0 licensing is approved. No further proof compilation is outstanding.
