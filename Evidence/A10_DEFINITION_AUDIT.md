# Does the Lean theorem exclude standard asynchronous automaticity?

**Verdict on 20 December 2026 — Yes.** I found no mismatch that weakens the
result. Lean accepted a two-way equivalence between the project predicate
and a separate encoding of the standard deterministic, endmarked, two-tape
definition. It then accepted the negative theorem on the binary tree-pair
group and on the dyadic interval group. These checks are now compiled
as part of the A10 certificate.

This audit targets the meaning of the statements. Recompilation alone would
not detect an extra hypothesis in the definition. The tests below use the
existing obstruction for the group-theoretic contradiction. They do not
supply an independent second proof of that obstruction.

## Reference definition and comparison

I used the two-tape conventions of Epstein, Cannon, Holt, Levy, Paterson and
Thurston, *Word Processing in Groups*, Chapter 7. The detailed comparisons
use the mathematical formulations listed below. No imported
theorem about equivalence of automata is needed for the checks.

Take a finite alphabet A with a map v to the group. Write π for its extension
to words by ordered multiplication. A finite-state word acceptor recognizes
a language L with π(L) equal to the group. For every letter a and also for
the empty word ε a two-tape multiplier must accept precisely

    (u,w) with u ∈ L, w ∈ L and π(ua) = π(w).

The case a = ε tests equality of represented elements. Each input has one
fresh endmarker. The current state determines the tape to read. A successful
run reads both inputs completely and reaches the accepting state. There is
no bound on how long it may stay on one tape.

| Possible way to prove too little | What was checked |
| --- | --- |
| Fix the four standard generators in advance | `AsyncMachines.lean` 26–28 quantifies over every finite alphabet and every map into the group. The four-letter spelling is introduced inside the proof. |
| Assume a bijection, geodesics, prefix closure or a delay bound | `TwoTapes.lean` 69–82 requires a regular covering language. The positive control below has infinitely many names for the same element and unbounded tape delay. |
| Use the wrong product or order | `Words.lean` 14–18 uses the ordered list product. The audit literally appends a letter to the first input. `append_rel` checks this gives right multiplication. The final theorem uses the ordinary multiplication of F. |
| Require extra multipliers for duplicate generators | Indexing by group value identifies identical relations. `textbook_iff` transports between letter indices plus ε and the image of the alphabet plus 1. |
| Accidentally pad or synchronize | `Endmarkers.lean` 9 appends exactly one marker to each word, including ε. `AsyncMachines.lean` 15–20 consumes one symbol from one tape. Both must be empty to finish. |
| Demand global rejection outside the dictionary | This is standard for the exact relation. The separate `Test` below allows any behavior outside L × L. The contradiction survives. |
| Restrict to a particular representation of F | `FReal/Binary.lean` 10 and the interval equivalence below give two explicit statements. |

Finite alphabets and state sets can be numbered using finite initial segments
of the natural numbers. Using Lean's small types loses no finite examples.
A DFA is used for the word acceptor, as in Mathlib's `Language.IsRegular`.
Finite nondeterministic word acceptors give the same languages by the subset
construction. Any convention requesting an inverse-closed alphabet, a named
identity letter or a finite presentation only narrows the possible witnesses.
The formal equivalence below uses the finite alphabet, explicit equality
multiplier convention.

## The main attack on the reader definition

The project allows a set of final states, no explicit marker phases, and a
total transition function. Its `Reader` has just one symbol argument to its
step function. This suffices because the state already specifies the tape.

The audit separately defines a partial automaton with five state classes,
one final state, two initial reading modes, two modes after a tape ends,
and the allowed arrow table in `Sorted`. Here “two initial reading modes”
means the unique initial state lies in either the left or the right class.
The two key results in [TextbookAutomaticity.lean](TextbookAutomaticity.lean) are

    sorted_iff R     : SortedRelation R ↔ machineRelation R
    textbook_iff H   : Textbook H ↔ AsynchronouslyAutomatic H

For the negative theorem only the forward implications are necessary.
An undefined transition goes to a nonaccepting sink, and the final state
cannot read any more symbols successfully. The reverse translation uses
three copies of the original states and a single final state. In a one-tape
copy a request for the exhausted tape has no transition. The final marker
can reach the unique accepting state exactly when the original reader would
accept. The formal proof checks the cases of either tape ending first, both
empty words and all remaining word lengths.

## Group identity and further adversarial tests

In the pinned PaperLib files under `GroupTheory/Thompson`,
`ArityPrefixSubst.lean` 567 and 773 defines the tree-pair homeomorphisms
and the order-preserving subgroup. `PrefixSubst.lean` 245 requires the leaf
index to stay fixed. Specializing the arity to `Fin 2` gives binary F.
`ArityCantorCoding.lean` 575–578 requires each partition piece to be
[k/2ⁿ,(k+1)/2ⁿ] in the binary case. `ArityPiecewiseLinear.lean` 32–37
maps corresponding pieces affinely, and line 885 gives the group isomorphism
`thompsonFnEquivIntervalSubgroup`. Thus the interval test uses precisely the
dyadic rearrangement description of F. The audit transfers the alphabet
valuation through the isomorphism and preserves the machines and the words.

* `noTextbookOnTrees` and `noTextbookOnInterval` are the standard negative statements.
* `noTestOnTrees` and `noTestOnInterval` also allow finite nondeterministic
  machines, including a choice of tape at each step. This second check
  bypasses the project's `Reader` and `Reads`. It converts accepting paths
  into regular schedules, erases legal endmarkers and restricts both tapes
  to L before using `not_quasi_automatic_F`.
* `control_group` proves that the project predicate holds on the trivial
  group with **every** word on a one-letter alphabet accepted. The reader
  first exhausts the left input and then exhausts the right. This supplies
  a nonvacuous test with repeated representatives and arbitrary delay.

Lean 4.36.0 accepted the checks. The printed dependencies of both
equivalences and all four negative statements were confined to
`propext`, `Classical.choice` and `Quot.sound`. The mathematical
identification of the reference prose with the explicit state table and
multiplier condition is the remaining human reading step. This report
makes that comparison inspectable. It does not assert a result about
unrelated notions of asynchronous combing.

## References used for the comparison

1. Maria Monks, [Asynchronously automatic languages and groups](https://www.mathematicalgemstones.com/maria/papers/Submitted_IJAC.pdf),
   §§2 and 4.1. Compare the sorted and semi-sorted automata, Theorem 2
   and the explicit ε-multiplier.
2. Mark Brittenham, Susan Hermiller and Derek Holt,
   [Algorithms and topology of Cayley graphs for groups](https://www.math.unl.edu/~shermiller2/webppr/autostackable.pdf),
   pp. 8–9, for the operational tape rule and endmarkers.
3. Sam Hughes and Motiejus Valiunas,
   [A note on asynchronously automatic groups and notions of non-positive curvature](https://samhughesmaths.github.io/Preprints/2023SHMV.pdf),
   Definitions 2.2–2.3. Their alphabet includes a letter for 1.
4. James Belk, [Thompson’s Group F](https://arxiv.org/pdf/0708.3609),
   §1.1, especially Theorem 1.1.2 and Corollary 1.1.3, for the interval model.

## Integrated sources and reproduction

The proof code from the original Markdown appendix now lives in the project.
The comparison retained all 51 named declarations with their proof bodies.

* [TextbookAutomaticity.lean](TextbookAutomaticity.lean) contains the 47 general declarations in `SemanticAudit`, including both translations, the positive control and the nondeterministic test.
* [Nonautomaticity.lean](Nonautomaticity.lean) contains the four specializations to F and `Automaticity.Line.theorem_one_textbook`. Import this module to use all results.
* [A10Audit.lean](A10Audit.lean) includes the original inspection commands and axiom checks. It also checks all other named A10 declarations and the interval isomorphism.

From `Automaticity Lean` on Francesco's Mac run

```sh
shasum -a 256 -c A10_SHA256.txt
./verify-a10.sh --full
```

The expected A10 output is 138 distinct axiom reports. See
[HANDOFF.md](HANDOFF.md) for the module order and Windows notes. The
Lean modules are authoritative. This document contains no duplicate proof
listing that could fall out of sync.
