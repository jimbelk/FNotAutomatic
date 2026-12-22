import EscapeEvents

/-! Disjoint integer slices of equal mass have null union in a finite
measure space. For the escape event the right shift permutes these slices. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal MeasureTheory

theorem integer_slices_null {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (A : ℤ → Set X) (meas : ∀ z, MeasurableSet (A z))
    (disj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (step : ∀ z, μ (A z) = μ (A (z-1))) : μ (⋃ z, A z) = 0 := by
  have eq : ∀ z : ℤ, μ (A z) = μ (A 0) := by
    intro z
    induction z using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step (i+1),add_sub_cancel_right,ih]
    | pred i ih => exact (step _).symm.trans ih
  have total : μ (⋃ z, A z) = ∑' _ : ℤ, μ (A 0) := by
    rw [measure_iUnion (fun i j hij => disj i j hij) meas]
    exact tsum_congr eq
  by_cases zero : μ (A 0) = 0
  · rw [total,zero,tsum_zero]
  · exact (measure_ne_top μ _ (total.trans (ENNReal.tsum_const_eq_top_of_ne_zero zero))).elim

variable {Ω : Set (Family G S)} {N : ℕ} {K : G → ℕ} {t : ℝ}

theorem escape_eq_iUnion (ht : Dyadic t) :
    {x : Ω | Escapes x.val t} = ⋃ z, {x : Ω | EscapeSlice x.val t z} := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := Escapes.stabilizes hx ht
    exact mem_iUnion.mpr ⟨z,hx,hz⟩
  · intro hx
    obtain ⟨_,hs⟩ := mem_iUnion.mp hx
    exact hs.1

theorem preimage_escapeSlice (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω)
    (props : ∀ x ∈ Ω, PathProperties letter (Excursion N) K x)
    (ht : Dyadic t) {h : G} (fix : run h t = t) (slope : exponent (MulOpposite.unop h) t = 1)
    (z : ℤ) :
    shiftOn inv h ⁻¹' {x : Ω | EscapeSlice x.val t (z-1)} =
      {x : Ω | EscapeSlice x.val t z} := by
  ext x
  exact shift_escapeSlice_iff ht (props x.val x.property)
    (props _ (inv x.val x.property h)) fix slope z

variable [MeasurableSpace Ω] [BorelSpace Ω]

theorem measure_escapes_zero (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω)
    (props : ∀ x ∈ Ω, PathProperties letter (Excursion N) K x)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (pres : ∀ h ∈ fixerGroup, ∀ A : Set Ω, μ (shiftOn inv h ⁻¹' A) = μ A)
    (ht : Dyadic t) : μ {x : Ω | Escapes x.val t} = 0 := by
  obtain ⟨h,hh,fix,slope⟩ := fixerGroup_fixes ht
  rw [escape_eq_iUnion ht]
  apply integer_slices_null μ _ (measurableSet_escapeSlice ht)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij (Stabilizes.unique hxi.2 hxj.2)
  · intro z
    rw [← preimage_escapeSlice inv props ht fix slope z,pres h hh]

end Automaticity.Line
