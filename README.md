# FNotAutomatic

Lean code verifying that Thompson's group F is not asynchronously automatic.

See the preprint *Thompson's group F is not automatic* by Belk, Bleak, Johnson, and Matucci.

The code uses Lean's Mathlib, as well as [TauCeti](https://github.com/TauCetiProject/TauCeti) and Google's [PaperLib](https://github.com/google-deepmind/formal-papers). We provide two versions:

1. [A version that requires Mathlib, TauCeti, and PaperLib.](Nonautomaticity-Google/)

2. [A standalone version that requires only Mathlib and incorporates the relevant portions of TauCeti and PaperLib.](Nonautomaticity-Standalone/)

Both versions have been compiled and verified using Lean 4.36.0. Each passed an audit of 401 Lean declarations, including the main theorems, with no dependencies on axioms other than the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

The Lean formalization developed for this paper was written by ChatGPT 6.3 Astra. Both versions are released under the [Apache License 2.0](LICENSE), with upstream attribution and license information supplied in each distribution.

See the [release report](Release-Report.md) for details of the verification.
