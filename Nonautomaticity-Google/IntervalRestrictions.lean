import GapRestrictions

/-! Section 4. Glue two finite families of restrictions at a common
endpoint, then induct on a finite set covering the interior cuts. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal

variable {w : ℕ → S} {a b c : ℝ} {N : ℕ}

theorem finite_restrictions_join (left : FiniteRestrictions w (Icc a b))
    (right : FiniteRestrictions w (Icc b c)) : FiniteRestrictions w (Icc a c) := by
  classical
  let join := fun (l : Icc a b → ℝ) (r : Icc b c → ℝ) (x : Icc a c) =>
    if h : x.val ≤ b then l ⟨x.val,x.property.1,h⟩
    else r ⟨x.val,le_of_not_ge h,x.property.2⟩
  apply (Set.Finite.image2 join left right).subset
  rintro _ ⟨i,rfl⟩
  refine mem_image2.mpr ⟨_,mem_range_self i,_,mem_range_self i,?_⟩
  funext x
  dsimp only [join]
  split <;> rfl

theorem finite_restrictions_of_cuts (fin : FiniteDyadicTrajectories w)
    {T : Set ℝ} (fT : T.Finite) :
    ∀ a c, a ∈ recurrentInputs w → c ∈ recurrentInputs w → a < c →
      (∀ x ∈ Ioo a c, x ∈ recurrentInputs w → x ∈ T) →
      FiniteRestrictions w (Icc a c) := by
  induction T, fT using Set.Finite.induction_on with
  | empty =>
    intro a c ha hc lt sub
    exact finite_gap_restrictions fin ⟨ha,hc,lt,fun x hx hr => sub x hx hr⟩
  | @insert b T _ _ ih =>
    intro a c ha hc lt sub
    have reduce : ∀ x ∈ Ioo a c, x ∈ recurrentInputs w → x ≠ b → x ∈ T := by
      intro x hx hr ne
      exact (mem_insert_iff.mp (sub x hx hr)).resolve_left ne
    by_cases cut : b ∈ Ioo a c ∧ b ∈ recurrentInputs w
    · apply finite_restrictions_join (b := b)
      · apply ih a b ha cut.2 cut.1.1
        intro x hx hr
        exact reduce x ⟨hx.1,hx.2.trans cut.1.2⟩ hr hx.2.ne
      · apply ih b c cut.2 hc cut.1.2
        intro x hx hr
        exact reduce x ⟨cut.1.1.trans hx.1,hx.2⟩ hr hx.1.ne'
    · apply ih a c ha hc lt
      intro x hx hr
      exact reduce x hx hr (by rintro rfl; exact cut ⟨hx,hr⟩)

theorem finite_interval_restrictions (seg : SegmentBounds w N)
    (fin : FiniteDyadicTrajectories w) (ha : a ∈ recurrentInputs w)
    (hc : c ∈ recurrentInputs w) (lt : a < c) : FiniteRestrictions w (Icc a c) :=
  finite_restrictions_of_cuts fin (recurrentInputs_locally_finite seg fin a c) a c ha hc lt
    (fun _ hx hr => ⟨hr,Ioo_subset_Icc_self hx⟩)

end Automaticity.Line
