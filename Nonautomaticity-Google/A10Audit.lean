import Nonautomaticity

open Automaticity Automaticity.Async Automaticity.Line FReal

#print Automaticity.Async.coded
#check Automaticity.Async.regular_coded
#check Automaticity.Async.regular_pull
#check Automaticity.Async.regular_congr
#check Automaticity.Async.regular_union
#check Automaticity.Async.regular_word
#check Automaticity.Async.regular_all
#check Automaticity.Async.regular_tail
#check Automaticity.Async.regular_prefix
#check Automaticity.Async.regular_split

#print Automaticity.Async.fstOut
#print Automaticity.Async.sndOut
#print Automaticity.Async.tape₁
#print Automaticity.Async.tape₂
#check Automaticity.Async.tape₁_append
#check Automaticity.Async.tape₂_append
#check Automaticity.Async.tape_lengths
#print Automaticity.Async.Rational
#print Automaticity.Async.serial
#check Automaticity.Async.serial_tapes
#check Automaticity.Async.rational_runs
#print Automaticity.Async.multRel
#print Automaticity.Async.covers
#print Automaticity.Async.generators
#print Automaticity.Async.RationalStructure
#print Automaticity.Async.QuasiAutomatic
#check Automaticity.Async.regular_projection

#print Automaticity.Async.loops
#print Automaticity.Async.removable
#print Automaticity.Async.pruned
#check Automaticity.Async.same_state
#check Automaticity.Async.regular_pruned
#check Automaticity.Async.covers_pruned
#check Automaticity.Async.long_run
#check Automaticity.Async.pump_one_tape
#check Automaticity.Async.finite_names

#print Automaticity.Async.starts
#check Automaticity.Async.regular_starts
#print Automaticity.Async.earlier
#check Automaticity.Async.regular_earlier
#check Automaticity.Async.lex_split
#print Automaticity.Async.badSuffix
#check Automaticity.Async.regular_badSuffix
#print Automaticity.Async.dominated
#check Automaticity.Async.regular_dominated
#check Automaticity.Async.regular_selector

#check Automaticity.Async.val_coded
#check Automaticity.Async.covers_coded
#check Automaticity.Async.rational_coded

#check Automaticity.Async.lift_cut
#check Automaticity.Async.tape_bound
#check Automaticity.Async.finite_ball
#check Automaticity.Async.finite_differences
#print Automaticity.Async.bounded
#check Automaticity.Async.rational_bounded
#check Automaticity.Async.bounded_mul
#check Automaticity.Async.all_bounded

#check Automaticity.Async.normal_comparison

#print Automaticity.Async.marked
#print Automaticity.Async.legal
#print Automaticity.Async.eraseMark
#check Automaticity.Async.erase_marked
#check Automaticity.Async.regular_legal
#print Automaticity.Async.MarkedRelation
#check Automaticity.Async.marked_rational

#print Automaticity.Async.Reader
#print Automaticity.Async.Reads
#print Automaticity.Async.machineRelation
#print Automaticity.Async.AsynchronouslyAutomatic
#print Automaticity.Async.schedule
#check Automaticity.Async.dead_schedule
#check Automaticity.Async.reads_schedule
#check Automaticity.Async.machine_marked
#check Automaticity.Async.async_quasi

#print Automaticity.Async.convolution
#check Automaticity.Async.convolution_tapes
#print Automaticity.Async.padded
#print Automaticity.Async.Automatic
#check Automaticity.Async.padded_rational
#check Automaticity.Async.automatic_quasi

#check Automaticity.Line.standard_surjective
#check Automaticity.Line.not_quasi_automatic_F
#check Automaticity.Line.not_asynchronously_automatic_F
#check Automaticity.Line.not_automatic_F
#check Automaticity.Line.theorem_one

-- Check the complete relation, including equality, on an arbitrary
-- finite alphabet. The language is only required to cover the group.
#print Automaticity.val
#print Automaticity.RegularNormal
#print Automaticity.Normal
#print FReal.Letter
#print Automaticity.Line.standardLetter
#check Automaticity.Line.obstruction_F
example : ¬ ∃ (A : Type) (_ : Finite A) (v : A → F) (L : Language A),
    L.IsRegular ∧ (∀ g, ∃ w ∈ L, val v w = g) ∧
    ∀ g ∈ insert (1 : F) (Set.range v), ∃ (Q : Type) (_ : Fintype Q) (M : Reader A Q),
      ∀ u w, (u ∈ L ∧ w ∈ L ∧ val v u * g = val v w) ↔
        Reads M M.start (u.map some ++ [none]) (w.map some ++ [none]) :=
  not_asynchronously_automatic_F

example : ¬ ∃ (A : Type) (_ : Finite A) (v : A → F) (L : Language A),
    L.IsRegular ∧ (∀ g, ∃ w ∈ L, val v w = g) ∧
    ∀ g ∈ insert (1 : F) (Set.range v), Language.IsRegular
      {z | ∃ u w, (u ∈ L ∧ w ∈ L ∧ val v u * g = val v w) ∧ convolution u w = z} :=
  not_automatic_F

#print axioms Automaticity.Async.coded
#print axioms Automaticity.Async.regular_coded
#print axioms Automaticity.Async.regular_pull
#print axioms Automaticity.Async.regular_congr
#print axioms Automaticity.Async.regular_union
#print axioms Automaticity.Async.regular_word
#print axioms Automaticity.Async.regular_all
#print axioms Automaticity.Async.regular_tail
#print axioms Automaticity.Async.regular_prefix
#print axioms Automaticity.Async.regular_split
#print axioms Automaticity.Async.fstOut
#print axioms Automaticity.Async.sndOut
#print axioms Automaticity.Async.tape₁
#print axioms Automaticity.Async.tape₂
#print axioms Automaticity.Async.tape₁_append
#print axioms Automaticity.Async.tape₂_append
#print axioms Automaticity.Async.tape_lengths
#print axioms Automaticity.Async.Rational
#print axioms Automaticity.Async.serial
#print axioms Automaticity.Async.serial_tapes
#print axioms Automaticity.Async.rational_runs
#print axioms Automaticity.Async.multRel
#print axioms Automaticity.Async.covers
#print axioms Automaticity.Async.generators
#print axioms Automaticity.Async.RationalStructure
#print axioms Automaticity.Async.QuasiAutomatic
#print axioms Automaticity.Async.regular_projection
#print axioms Automaticity.Async.loops
#print axioms Automaticity.Async.removable
#print axioms Automaticity.Async.pruned
#print axioms Automaticity.Async.same_state
#print axioms Automaticity.Async.regular_pruned
#print axioms Automaticity.Async.covers_pruned
#print axioms Automaticity.Async.long_run
#print axioms Automaticity.Async.pump_one_tape
#print axioms Automaticity.Async.finite_names
#print axioms Automaticity.Async.starts
#print axioms Automaticity.Async.regular_starts
#print axioms Automaticity.Async.earlier
#print axioms Automaticity.Async.regular_earlier
#print axioms Automaticity.Async.lex_split
#print axioms Automaticity.Async.badSuffix
#print axioms Automaticity.Async.regular_badSuffix
#print axioms Automaticity.Async.dominated
#print axioms Automaticity.Async.regular_dominated
#print axioms Automaticity.Async.regular_selector
#print axioms Automaticity.Async.val_coded
#print axioms Automaticity.Async.covers_coded
#print axioms Automaticity.Async.rational_coded
#print axioms Automaticity.Async.lift_cut
#print axioms Automaticity.Async.tape_bound
#print axioms Automaticity.Async.finite_ball
#print axioms Automaticity.Async.finite_differences
#print axioms Automaticity.Async.bounded
#print axioms Automaticity.Async.rational_bounded
#print axioms Automaticity.Async.bounded_mul
#print axioms Automaticity.Async.all_bounded
#print axioms Automaticity.Async.normal_comparison
#print axioms Automaticity.Async.marked
#print axioms Automaticity.Async.legal
#print axioms Automaticity.Async.eraseMark
#print axioms Automaticity.Async.erase_marked
#print axioms Automaticity.Async.regular_legal
#print axioms Automaticity.Async.MarkedRelation
#print axioms Automaticity.Async.marked_rational
#print axioms Automaticity.Async.Reader
#print axioms Automaticity.Async.Reads
#print axioms Automaticity.Async.machineRelation
#print axioms Automaticity.Async.AsynchronouslyAutomatic
#print axioms Automaticity.Async.schedule
#print axioms Automaticity.Async.dead_schedule
#print axioms Automaticity.Async.reads_schedule
#print axioms Automaticity.Async.machine_marked
#print axioms Automaticity.Async.async_quasi
#print axioms Automaticity.Async.convolution
#print axioms Automaticity.Async.convolution_tapes
#print axioms Automaticity.Async.padded
#print axioms Automaticity.Async.Automatic
#print axioms Automaticity.Async.padded_rational
#print axioms Automaticity.Async.automatic_quasi
#print axioms Automaticity.Line.standard_surjective
#print axioms Automaticity.Line.not_quasi_automatic_F
#print axioms Automaticity.Line.not_asynchronously_automatic_F
#print axioms Automaticity.Line.not_automatic_F
#print axioms Automaticity.Line.theorem_one

-- The definition audit is part of the certificate. Check both models
-- of Thompson's group and the relaxed nondeterministic formulation.
#print SemanticAudit.Sorted
#print SemanticAudit.SortedRelation
#print SemanticAudit.Textbook
#print SemanticAudit.Test
#check SemanticAudit.sorted_iff
#check SemanticAudit.textbook_iff
#check SemanticAudit.noTextbookOnTrees
#check SemanticAudit.noTextbookOnInterval
#check SemanticAudit.noTestOnTrees
#check SemanticAudit.noTestOnInterval
#check SemanticAudit.control_group
#check Automaticity.Line.theorem_one_textbook

example : (¬ SemanticAudit.Textbook F) ∧ (¬ Automatic F) := theorem_one_textbook
example : ¬ SemanticAudit.Textbook (ThompsonGroupVn.thompsonFnIntervalSubgroup 2 le_rfl) :=
  SemanticAudit.noTextbookOnInterval

#print axioms SemanticAudit.Phase
#print axioms SemanticAudit.Book
#print axioms SemanticAudit.CanL
#print axioms SemanticAudit.CanR
#print axioms SemanticAudit.Runs
#print axioms SemanticAudit.headLeft
#print axioms SemanticAudit.advance
#print axioms SemanticAudit.completedReader
#print axioms SemanticAudit.toReader
#print axioms SemanticAudit.fromReader
#print axioms SemanticAudit.complete_iff
#print axioms SemanticAudit.Sorted
#print axioms SemanticAudit.Zone
#print axioms SemanticAudit.part
#print axioms SemanticAudit.edge
#print axioms SemanticAudit.sortReader
#print axioms SemanticAudit.sorted_ok
#print axioms SemanticAudit.phases_exclusive
#print axioms SemanticAudit.peelL
#print axioms SemanticAudit.peelR
#print axioms SemanticAudit.readsL
#print axioms SemanticAudit.readsR
#print axioms SemanticAudit.stop_iff
#print axioms SemanticAudit.step_eq
#print axioms SemanticAudit.finishGood
#print axioms SemanticAudit.onlyL_iff
#print axioms SemanticAudit.onlyR_iff
#print axioms SemanticAudit.both_iff
#print axioms SemanticAudit.SortedRelation
#print axioms SemanticAudit.sorted_iff
#print axioms SemanticAudit.Textbook
#print axioms SemanticAudit.append_rel
#print axioms SemanticAudit.textbook_iff
#print axioms SemanticAudit.transportTextbook
#print axioms SemanticAudit.control
#print axioms SemanticAudit.all_pairs
#print axioms SemanticAudit.control_group
#print axioms SemanticAudit.Machine
#print axioms SemanticAudit.Walk
#print axioms SemanticAudit.acceptsPair
#print axioms SemanticAudit.leftToPath
#print axioms SemanticAudit.pathToLeft
#print axioms SemanticAudit.nfaMarked
#print axioms SemanticAudit.Test
#print axioms SemanticAudit.restrict_pair
#print axioms SemanticAudit.checkTest
#print axioms SemanticAudit.transportTest
#print axioms SemanticAudit.noTextbookOnTrees
#print axioms SemanticAudit.noTextbookOnInterval
#print axioms SemanticAudit.noTestOnTrees
#print axioms SemanticAudit.noTestOnInterval
#print axioms Automaticity.Line.theorem_one_textbook
#print axioms ThompsonGroupVn.thompsonFnEquivIntervalSubgroup
