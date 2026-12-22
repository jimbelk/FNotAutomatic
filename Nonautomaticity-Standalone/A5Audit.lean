import SimultaneousRecurrence

open Automaticity Automaticity.Line FReal Set Filter MulOpposite

#print Automaticity.Line.FiniteTrajectory
#check Automaticity.Line.take_rayPrefix
#check Automaticity.Line.pathPoint_segment
#check Automaticity.Line.pathPoint_excursion
#check Automaticity.Line.not_escapes_iff_frequent
#check Automaticity.Line.return_bounds
#check Automaticity.Line.finiteTrajectory_of_frequent
#check Automaticity.Line.finiteTrajectory_iff_not_escapes

#print Automaticity.Line.shiftOn
#check Automaticity.Line.continuous_shiftOn
#print Automaticity.Line.fixerAction
#check Automaticity.Line.invariant_probability

#check Automaticity.Line.measurableSet_pathVertex
#check Automaticity.Line.measurableSet_eventually_nat
#check Automaticity.Line.measurableSet_escapes
#check Automaticity.Line.measurableSet_stabilizes
#check Automaticity.Line.measurableSet_escapeSlice

#check Automaticity.Line.integer_slices_null
#check Automaticity.Line.escape_eq_iUnion
#check Automaticity.Line.preimage_escapeSlice
#check Automaticity.Line.measure_escapes_zero

#check Automaticity.Line.measurableSet_finiteTrajectories
#check Automaticity.Line.ae_simultaneous_returns
#check Automaticity.Line.ae_finiteTrajectories
#check Automaticity.Line.measure_finiteTrajectories_one
#check Automaticity.Line.simultaneous_recurrence
#check Automaticity.Line.regular_recurrent_path
#check Automaticity.Line.regular_recurrent_ray

-- Check the manuscript's quantifier order with the trajectory predicate expanded.
example {Ω : Set (Family G S)} {N : ℕ} {K : G → ℕ}
    (ne : Ω.Nonempty) (compact : IsCompact Ω)
    (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω)
    (props : ∀ x ∈ Ω, PathProperties letter (Excursion N) K x) :
    ∃ x ∈ Ω, ∀ t : ℝ, Dyadic t →
      (range fun i => run (val letter (rayPrefix (x 1) i)) t).Finite :=
  simultaneous_recurrence ne compact inv props

-- No invariant measure, fixer, space or exceptional set is assumed here.
example {L : Language S} {K : G → ℕ} (hn : RegularNormal letter L) (comp : Compared L K) :
    ∃ (N : ℕ) (w : ℕ → S),
      (∀ E : Set G, E.Finite → ∀ᶠ i in atTop, val letter (rayPrefix w i) ∉ E) ∧
      (∀ a b, Excursion N ((rayPrefix w b).drop a)) ∧
      ∀ t : ℝ, Dyadic t → (range fun i => run (val letter (rayPrefix w i)) t).Finite :=
  regular_recurrent_ray hn comp

#print axioms Automaticity.Line.FiniteTrajectory
#print axioms Automaticity.Line.take_rayPrefix
#print axioms Automaticity.Line.pathPoint_segment
#print axioms Automaticity.Line.pathPoint_excursion
#print axioms Automaticity.Line.not_escapes_iff_frequent
#print axioms Automaticity.Line.return_bounds
#print axioms Automaticity.Line.finiteTrajectory_of_frequent
#print axioms Automaticity.Line.finiteTrajectory_iff_not_escapes
#print axioms Automaticity.Line.shiftOn
#print axioms Automaticity.Line.continuous_shiftOn
#print axioms Automaticity.Line.fixerAction
#print axioms Automaticity.Line.invariant_probability
#print axioms Automaticity.Line.measurableSet_pathVertex
#print axioms Automaticity.Line.measurableSet_eventually_nat
#print axioms Automaticity.Line.measurableSet_escapes
#print axioms Automaticity.Line.measurableSet_stabilizes
#print axioms Automaticity.Line.measurableSet_escapeSlice
#print axioms Automaticity.Line.integer_slices_null
#print axioms Automaticity.Line.escape_eq_iUnion
#print axioms Automaticity.Line.preimage_escapeSlice
#print axioms Automaticity.Line.measure_escapes_zero
#print axioms Automaticity.Line.measurableSet_finiteTrajectories
#print axioms Automaticity.Line.ae_simultaneous_returns
#print axioms Automaticity.Line.ae_finiteTrajectories
#print axioms Automaticity.Line.measure_finiteTrajectories_one
#print axioms Automaticity.Line.simultaneous_recurrence
#print axioms Automaticity.Line.regular_recurrent_path
#print axioms Automaticity.Line.regular_recurrent_ray
