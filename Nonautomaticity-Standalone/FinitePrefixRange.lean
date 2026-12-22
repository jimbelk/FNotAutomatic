import TranslationBarriers

/-! Section 4, Proposition p123-finite. Once the exterior translations
hold, the restriction to the closed middle interval determines the map. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal

theorem finite_range_of_tail_determined {α β : Type*} {f : ℕ → α} {g : ℕ → β}
    (fg : (range g).Finite) (n : ℕ)
    (determined : ∀ i ≥ n, ∀ j ≥ n, g i = g j → f i = f j) :
    (range f).Finite := by
  let fiber (y : β) := {x : α | ∃ i ≥ n, g i = y ∧ f i = x}
  have small : ∀ y, (fiber y).Subsingleton := by
    rintro y _ ⟨i,hi,ei,rfl⟩ _ ⟨j,hj,ej,rfl⟩
    exact determined i hi j hj (ei.trans ej.symm)
  apply (((finite_Iio n).image f).union (fg.biUnion fun y _ => (small y).finite)).subset
  rintro _ ⟨i,rfl⟩
  rcases lt_or_ge i n with hi|hi
  · exact Or.inl ⟨i,hi,rfl⟩
  · exact Or.inr (mem_iUnion₂.mpr ⟨_,mem_range_self i,i,hi,rfl,rfl⟩)

theorem eventual_restriction_determines {w : ℕ → S} {N : ℕ}
    (seg : SegmentBounds w N) (fin : FiniteDyadicTrajectories w) :
    ∃ (a c : ℝ) (n : ℕ), FiniteRestrictions w (Icc a c) ∧
      ∀ i ≥ n, ∀ j ≥ n, rayRestriction w (Icc a c) i = rayRestriction w (Icc a c) j →
        rayElement w i = rayElement w j := by
  obtain ⟨a,c,n,ha,hc,lt,tr⟩ := exterior_translations seg fin
  refine ⟨a,c,n,finite_interval_restrictions seg fin ha hc lt,?_⟩
  intro i hi j hj e
  have same : ∀ x ∈ Icc a c, rayValue w x i = rayValue w x j :=
    fun x hx => congrFun e ⟨x,hx⟩
  apply run_ext
  intro x
  change rayValue w x i = rayValue w x j
  rcases le_total x a with l|l
  · rw [(tr i hi).1 x l,(tr j hj).1 x l,same a (left_mem_Icc.mpr lt.le)]
  rcases le_total x c with r|r
  · exact same x ⟨l,r⟩
  · rw [(tr i hi).2 x r,(tr j hj).2 x r,same c (right_mem_Icc.mpr lt.le)]

/-- Proposition p123-finite for an arbitrary ray. There is no assumption
of regularity, comparison, properness, or membership in a path space. -/
theorem finite_prefix_range {w : ℕ → S} {N : ℕ}
    (seg : ∀ a b, Excursion N ((rayPrefix w b).drop a))
    (fin : ∀ t : ℝ, Dyadic t → (range fun i => run (ev (rayPrefix w i)) t).Finite) :
    (range fun i => ev (rayPrefix w i)).Finite := by
  obtain ⟨a,c,n,h,det⟩ := eventual_restriction_determines seg fin
  exact finite_range_of_tail_determined h n det

end Automaticity.Line
