# Thompson’s group F is not automatic

Google-dependent Lean distribution of the nonautomaticity proof. Lake fetches Google DeepMind’s FormalPapers and its locked dependencies, including Mathlib and TauCeti. The Google repository is large. Only the imported modules are needed for the proof. FReal is included. No separate Thompson group checkout is required.

## Verify

Install Lean via elan, Git, and Python 3.10 or later. In a fresh checkout, run the following commands from the repository root. The toolchain file selects Lean 4.36.0. Keep the committed Lake manifest to retain the tested revisions.

```sh
lake exe cache get
python verify.py
```

The cache is optional and can save considerable compilation time. On systems with a versioned Python executable, use `python3 verify.py`. The script checks the SHA-256 manifest, clears inherited `LEAN_PATH`, builds the proof and two additional audit dependencies and runs the smoke tests. It then checks all 12 audit files in the Lake environment, prints their statements and dependency reports, and requires 401 distinct reports using only `propext`, `Classical.choice` and `Quot.sound` or a subset. Run it on the unmodified release tree. To work on the proofs directly, use the following commands.

```sh
lake build +Nonautomaticity +Departure +FixerDerivative
lake env lean A9Audit.lean
lake env lean A10Audit.lean
```

The default `lake build` includes all 76 paper modules. For use in Lean, import `Nonautomaticity` and open `Automaticity.Line`.

## Guide to the results

The numbering follows the first two introductory theorems in the manuscript. The A10 source snapshot dates to 20 December 2026. The formalization supplies its own automaton argument, so the intermediate lemmas need not correspond line by line to a revised exposition.

| Manuscript | Lean declaration | Meaning |
| --- | --- | --- |
| Theorem 1 | `Automaticity.Line.theorem_one` | F is neither asynchronously automatic nor automatic. |
| Theorem 1, alternate definition | `Automaticity.Line.theorem_one_textbook` | Same conclusions with a deterministic partial endmarked two-tape machine and synchronous padded convolution. |
| Theorem 2 | `Automaticity.Line.obstruction_F` | For any regular language of unique normal forms over the four standard letters, no function of the relative endpoint bounds the Hausdorff distance of the two prefix sets for every pair. |
| Theorem 2, right action | `Automaticity.Line.theorem_two` | Numerical distance statement in the opposite group. |

Theorem 1 has no extra hypotheses. `Automaticity.Line.not_quasi_automatic_F` excludes even rational multiplier relations. An arbitrary finite alphabet maps into F, and the regular language need only map onto F. The relations include equality and right multiplication by every letter. Theorem 2 uses a bijective language and the argument π(u)⁻¹π(v). Prefixes include both endpoints. [ObstructionF.lean](ObstructionF.lean) transports the obstruction by inversion into the opposite group and inverts each letter without reversing its position.

`FReal.F` abbreviates `thompsonFn (Fin 2)`. [Nonautomaticity.lean](Nonautomaticity.lean) also proves `SemanticAudit.noTextbookOnInterval` for the group of homeomorphisms matching pairs of standard dyadic subdivisions by affine maps. The isomorphism is proved in PaperLib. [TextbookAutomaticity.lean](TextbookAutomaticity.lean) proves `SemanticAudit.textbook_iff` and checks a positive example. Identifying the stated definitions with the terminology in the literature remains a mathematical reading of the definitions. Compare Epstein et al., *Word Processing in Groups*, chapter 7, and Blanchette, [Quasi-automatic groups are asynchronously automatic](https://arxiv.org/abs/1906.01521).

## Provenance

[Inventory](inventory.json) lists every selected source, dependency edges, hashes, package totals, and the boundary at Mathlib. The 76 paper files match the A10 manifest whose SHA-256 is `01bf273c2bf8e81a55d07e84de8fe1c38d72fc0dfd5a732faf017e8e17d808f4`. Of the 62 mathematical modules, 60 are reachable from the main import. The audits additionally use `Departure` and `FixerDerivative`. The remaining files are 12 audits and two smoke tests.

The original A10 checkpoint records a separate LeanChecker replay of 12 final proof modules on macOS. This is historical evidence. The commands above check the present sources with Lean and inspect axiom dependencies. They do not repeat that separate replay.

## License

The paper formalization, FReal, verification scripts and documentation are licensed under the [Apache License, Version 2.0](LICENSE.md) (SPDX identifier `Apache-2.0`).

See [third-party notices and references](THIRD_PARTY_NOTICES.md) for upstream attribution, license texts and source revisions.
