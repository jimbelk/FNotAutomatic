import RecurrentGaps

/-! Section 4. On a closed recurrent gap an initial prefix is fixed.
All subsequent changes are affine in the coordinates of that prefix. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal

def rayRestriction (w : ℕ → S) (A : Set ℝ) (i : ℕ) : A → ℝ :=
  fun x => rayValue w x.val i

def FiniteRestrictions (w : ℕ → S) (A : Set ℝ) : Prop :=
  (range (rayRestriction w A)).Finite

variable {w : ℕ → S} {a c : ℝ}

/-- The fixed prefix need not be affine in the original coordinates. -/
theorem GapChart.formula (chart : GapChart w a c) :
    ∃ (n : ℕ) (I : Cell), ∀ i ≥ n, ∀ x ∈ Icc a c,
      rayValue w x i = rayValue w a i + (rayValue w c i - rayValue w a i) / I.len *
        (rayValue w x n - I.left) := by
  obtain ⟨n,I,ha,hc,tiles⟩ := chart
  refine ⟨n,I,?_⟩
  intro i hi x hx
  obtain ⟨J,H⟩ := tiles i hi
  have inside : rayValue w x n ∈ I.closed :=
    ⟨ha.symm.trans_le ((rayValue_strictMono w n).monotone hx.1),
      ((rayValue_strictMono w n).monotone hx.2).trans_eq hc⟩
  have e := H.formula inside
  have hl := H.left
  have hr := H.right
  rw [← ha,ray_transfer] at hl
  rw [← hc,ray_transfer] at hr
  rw [ray_transfer,Cell.scale,← J.length_eq,← hl,← hr] at e
  exact e

theorem finite_gap_restrictions (fin : FiniteDyadicTrajectories w) (g : RecurrentGap w a c) :
    FiniteRestrictions w (Icc a c) := by
  obtain ⟨n,I,form⟩ := (g.chart fin).formula
  let build := fun (l r : ℝ) (x : Icc a c) =>
    l + (r-l) / I.len * (rayValue w x.val n - I.left)
  have tail := Set.Finite.image2 build (fin a g.1.1) (fin c g.2.1.1)
  apply (((finite_Iio n).image (rayRestriction w (Icc a c))).union tail).subset
  rintro _ ⟨i,rfl⟩
  rcases lt_or_ge i n with hi|hi
  · exact Or.inl ⟨i,hi,rfl⟩
  · exact Or.inr (mem_image2.mpr ⟨_,mem_range_self i,_,mem_range_self i,
      funext fun x => (form i hi x.val x.property).symm⟩)

/-- Both assertions of the recurrent-gaps lemma. -/
theorem recurrent_gaps (fin : FiniteDyadicTrajectories w) :
    ¬ BddBelow (recurrentInputs w) ∧ ¬ BddAbove (recurrentInputs w) ∧
    ∀ a c, RecurrentGap w a c → FiniteRestrictions w (Icc a c) :=
  ⟨(recurrentInputs_unbounded fin).1,(recurrentInputs_unbounded fin).2,
    fun _ _ g => finite_gap_restrictions fin g⟩

end Automaticity.Line
