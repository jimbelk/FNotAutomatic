# A10 — Theorem 1 for Thompson's group F

20 December 2026. **Both conclusions of Theorem 1 are proved in Lean.**
The target is `p123-main` in [Automaticity-2026-12-20.tex](Automaticity-2026-12-20.tex).
The deduction replaces the appeals to the automatic-group literature at
lines 693–709 by a direct automaton argument. The manuscript is unchanged.

## Entry point

```lean
import Nonautomaticity
open Automaticity.Async Automaticity.Line FReal

#check not_quasi_automatic_F
#check not_asynchronously_automatic_F
#check not_automatic_F
#check theorem_one
#check SemanticAudit.textbook_iff
#check SemanticAudit.noTextbookOnTrees
#check SemanticAudit.noTextbookOnInterval
#check theorem_one_textbook
#print axioms Automaticity.Line.theorem_one
#print axioms Automaticity.Line.theorem_one_textbook

example : (¬ AsynchronouslyAutomatic F) ∧ (¬ Automatic F) := theorem_one
example : (¬ SemanticAudit.Textbook F) ∧ (¬ Automatic F) := theorem_one_textbook
```

The negative conclusions have no hypotheses. The group is `FReal.F`, the abbreviation
for `thompsonFn (Fin 2)` in `FReal/Binary.lean`. Products in the deduction use
its usual multiplication throughout. The result uses the A9 statement
`Automaticity.Line.obstruction_F`, which already transports Theorem 2 from
the opposite group used for the right action.

## What the predicates assert

The project defines the predicates in `Automaticity.Async`. In each case
the existential data are a finite alphabet A, any map v from A into the
group and a regular language L of words over A mapping onto the group.
Words may be empty. Neither uniqueness of representatives nor injectivity
of v nor a symmetric alphabet is required. For each g in the range of v
and for the identity, the machine must recognize exactly the pairs

    u ∈ L,  w ∈ L,  val v u · g = val v w.

Taking g equal to the identity gives equality of group values on L.
The additional checks in [A10Audit.lean](A10Audit.lean) expand both
machine statements down to the tape and convolution definitions.

* [AsyncMachines.lean](AsyncMachines.lean) defines `AsynchronouslyAutomatic`.
  Each state of a deterministic finite reader specifies which tape to
  read next. Its transition consumes one symbol from that tape. The two
  inputs each carry one terminal marker. Acceptance requires both inputs
  to be exhausted and the final state to accept. Runs have no delay bound.
* [SyncMachines.lean](SyncMachines.lean) defines `Automatic` by regularity
  of the language of right-padded convolutions of each multiplier relation.
  The shorter input is padded with `none`. There is no final all-padding column.
* [TwoTapes.lean](TwoTapes.lean) defines `QuasiAutomatic` by rational
  multiplier relations. A regular language over A ⊕ A gives all successful
  interleavings by the two projections. The theorem `rational_runs` also
  allows a finite run alphabet with two arbitrary word outputs per symbol.

Both machine models imply this last predicate in Lean. The asynchronous
proof checks agreement between the inductive reader and a DFA on tagged
inputs. [Endmarkers.lean](Endmarkers.lean) restricts the DFA to legal
marked inputs on each tape before erasing the markers. The synchronous
proof recovers both inputs from their padded convolution. Thus the
contradiction for rational multipliers proves the two conclusions separately.

For terminology compare B. Blanchette, [Quasi-automatic groups are
asynchronously automatic](https://arxiv.org/abs/1906.01521), section
“Context and definitions”. The formalization permits the empty word.
It uses no theorem from that reference as an assumption.

## Definition audit included in the certificate

[TextbookAutomaticity.lean](TextbookAutomaticity.lean) proves equivalence
of the two machine conventions and of the group predicates. The four
specializations in [Nonautomaticity.lean](Nonautomaticity.lean) cover
the standard definition and a nondeterministic test on both the tree-pair
and dyadic interval groups. [A10_DEFINITION_AUDIT.md](A10_DEFINITION_AUDIT.md)
gives the comparison with the literature and the positive control.
The original proof of the obstruction remains unchanged.

## How the proof reaches Theorem 2

The general lemma [normal_comparison](AutomaticBridge.lean) takes a
group with rational multipliers and any finite target alphabet whose
word evaluation is surjective. It produces a regular language of unique
representatives on the target alphabet and a function K on the group
bounding the vertex Hausdorff distances by the relative element.

1. **Translate the words.** Choose one target spelling of each original
   letter. [RegularCoding.lean](RegularCoding.lean) proves regularity under
   substitution and inverse substitution, allowing erasure.
   [MultiplierCoding.lean](MultiplierCoding.lean) proves that each original
   multiplier relation remains rational after substitution. Each translated
   word has an original preimage with the same group value. No composition
   theorem for rational relations is needed.
2. **Control the prefixes.** In [MultiplierBounds.lean](MultiplierBounds.lean)
   fix a multiplier g. At a given live state choose one accepting continuation
   with tape values X and Y. If the preceding prefixes have values A and B,
   then AXg = BY, so A⁻¹B = XgY⁻¹ depends only on the state. These differences
   and their inverses form a finite set and fit in a single word ball.
   Every prefix on either tape occurs at a cut of the interleaving. This
   proves both directed bounds. Surjectivity supplies intermediate words
   and the Hausdorff triangle inequality extends the bounds to products
   of original generators. Choosing a radius for each group element gives K.
3. **Make the fibres finite.** In [FiniteNames.lean](FiniteNames.lean) let
   q be the number of states of an equality DFA. Discard a word if it
   contains a nonempty identity block of length at most q whose deletion
   leaves an accepted word. This is a regular test and preserves a shortest
   word for every element. Fix one original name of length m. If an equality
   run against this name has at least q(m+1) steps, some chunk of q steps
   reads only the first tape. A nonempty state loop in it can be deleted.
   The other tape is unchanged, so group cancellation shows the deleted
   block has value one. Hence surviving names for this element have bounded
   length and form a finite set.
4. **Select the least word.** [LexSelector.lean](LexSelector.lean) detects
   a lexicographically earlier competitor by splitting at the first
   difference, including the case of a proper prefix. The residual language
   depends only on the DFA state after the common prefix. Equality of values
   cancels that prefix. One fixed reaching word for each reachable state
   therefore suffices to test competitors by regular restriction and
   projection of the equality machine. The complement inside the pruned
   language selects exactly one word per fibre. Finiteness in step 3 is
   essential because lexicographic order need not be well-founded.
5. **Specialize to F.** [Nonautomaticity.lean](Nonautomaticity.lean)
   proves surjectivity for the four standard letters using `ev_surjective`
   and `ev_flipWord`, applies the general lemma and invokes A9. No geodesic
   choice or explicit formula for K is needed by Theorem 2.

## Reproduction on Francesco's Mac

From `Automaticity Lean` with the sibling `LocalBuild` environment, run

```sh
shasum -a 256 -c A10_SHA256.txt
./verify-a10.sh --full
```

The alternative `./verify-a10.sh --reuse-baseline` reuses the A0 proof
artifacts after matching their sources. Both modes retain the earlier audits,
check the cumulative manifest and compare the compiled source copies.
The A10 verifier checks an axiom report for every named declaration in
the twelve A10 proof files and also checks the imported interval isomorphism.
Both smoke tests run during verification. The verifier rejects unexpected
axioms and diagnostics.

The helper `prepare-a10-overlay.py` reads the A5 cache and prepares the
two additional pinned PaperLib imports, `Computability.Automata.KleeneClosure`
and `GroupTheory.GeometricGroupTheory.Biautomatic`, in the private A10
overlay. The latter supplies word-labelled finite automata. All binaries
and logs stay under `../LocalBuild/.lake/build/`. For a private Lean session
use `automaticity-audit-mac` and `automaticity-merged-a10`, in that order,
ahead of the normal Lake path.

For the additional kernel replay run the following from `LocalBuild`
after compilation. Each invocation uses a fresh Lean process.

```sh
lake env sh -eu <<'REPLAY'
b="$PWD/.lake/build"
export LEAN_PATH="$b/automaticity-audit-mac:$b/automaticity-merged-a10:$LEAN_PATH"
cd "$b/automaticity-audit-mac"
for m in RegularCoding TwoTapes FiniteNames LexSelector MultiplierCoding \
  MultiplierBounds AutomaticBridge Endmarkers AsyncMachines SyncMachines TextbookAutomaticity Nonautomaticity
do
  printf 'import LeanChecker\n#eval replayFromImports `%s\n' "$m" > "Replay$m.lean"
  lean "Replay$m.lean"
done
REPLAY
```

## Verification record after integrating the definition audit

On 20 December 2026 both `./verify-a10.sh --full` and a separate build
starting with zero paper objects on the Lean import path passed with
Lean 4.36.0 on Francesco's Mac. Both used the existing pinned dependencies.

| Check | Result |
| --- | --- |
| Proof modules | 62 passed, 6,171 lines, empty compiler logs |
| Audit modules | 12 passed, 401 distinct declarations |
| Smoke tests | Both passed |
| A10 proof modules | 12 passed, 1,440 lines |
| A10 axiom reports | 137 project declarations plus the interval isomorphism |
| Source integrity | All 76 Lean files and all 89 manifest entries verified |
| Kernel replay | Each of the 12 A10 proof modules passed in a separate Lean process |

The axiom lists of the original 348 audited declarations were unchanged.
The new reports cover the 51 declarations from the definition audit,
`Automaticity.Line.theorem_one_textbook` and the imported interval
isomorphism. The theorem and the four model-specific negative statements
use only `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx`
or unapproved axioms were found. Both documentation examples compiled.

The separate FReal audit checked 485 declarations. The FReal build
reported its existing module-system import warnings. No shared FReal
sources, dependency packages, earlier manifests or manuscript were changed.

The standard build writes `A10Audit.txt` under
`../LocalBuild/.lake/build/automaticity-audit-mac/`. The integration
run's `full.log`, `compile.log`, `audit-summary.log`, `integrated-replay.log`,
`A10Handoff.log` and `A10Example.log` are under
`../LocalBuild/.lake/build/automaticity-integrated.K3UQneYq/`. The latter directory is a
record of this run and need not exist to reproduce the certificate.
Windows reproduction remains untested.
