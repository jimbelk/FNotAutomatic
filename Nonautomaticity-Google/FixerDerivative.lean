import AmenableFixers
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Interpret the right slope of the fixer in Mathlib's calculus API.
The recurrence argument can use the lighter import AmenableFixers. -/
noncomputable section
namespace Automaticity.Line
open FReal Set TauCeti

theorem act_hasDerivWithinAt_right (g : F) (t : ℝ) :
    HasDerivWithinAt (⇑(act g)) ((2:ℝ) ^ exponent g t) (Ici t) t := by
  obtain ⟨b,hb,h⟩ := slope_spec g t
  have hd : HasDerivAt (fun y : ℝ => act g t + (2:ℝ)^exponent g t * (y-t))
      ((2:ℝ)^exponent g t) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).sub_const t).const_mul ((2:ℝ)^exponent g t)).const_add (act g t)
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (mem_Ici.mpr le_rfl)
  filter_upwards [Icc_mem_nhdsGE hb] with y hy
  exact h y hy

theorem act_right_derivative (g : F) (t : ℝ) :
    derivWithin (⇑(act g)) (Ici t) t = (2:ℝ)^exponent g t :=
  (act_hasDerivWithinAt_right g t).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Lemma p123-amen in F itself, with the right derivative in the sense
of real calculus and the subgroup carrying the discrete topology. -/
theorem amenable_fixer_lemma :
    letI : TopologicalSpace F := ⊥
    letI : DiscreteTopology F := discreteTopology_bot F
    ∃ H : Subgroup F, Amenable H ∧ ∀ t : ℝ, Dyadic t →
      ∃ h ∈ H, act h t = t ∧ derivWithin (⇑(act h)) (Ici t) t = 2 := by
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := discreteTopology_bot F
  obtain ⟨H,hH,fixers⟩ := exists_amenable_fixers_F
  refine ⟨H,hH,fun t ht => ?_⟩
  obtain ⟨h,hh,fix,exp,_⟩ := fixers t ht
  exact ⟨h,hh,fix,by rw [act_right_derivative,exp,zpow_one]⟩

end Automaticity.Line
