import Separated

/-! Products of disjointly supported bumps, described by their restrictions. -/
noncomputable section
namespace Automaticity.Line
open FReal Set MulOpposite

def motion (I : Cell) (n : ℕ) : G := (op I.bump)^n

theorem motion_step (I : Cell) (n : ℕ) (x : ℝ) :
    run (motion I (n+1)) x = act I.bump (run (motion I n) x) := by
  rw [motion,pow_succ,run_mul]
  rfl

theorem motion_outside {I : Cell} {x : ℝ} (hx : x ∉ I.inside) (n : ℕ) :
    run (motion I n) x = x := by
  induction n with
  | zero => simp [motion]
  | succ n ih =>
    rw [motion_step,ih]
    exact (show Supported I.bump I.inside from I.bump_support.subset).fix hx

theorem motion_inside {I : Cell} {x : ℝ} (hx : x ∈ I.inside) (n : ℕ) :
    run (motion I n) x ∈ I.inside := by
  induction n with
  | zero => simpa [motion] using hx
  | succ n ih =>
    rw [motion_step]
    rw [← I.bump_support] at ih ⊢
    exact support_stable ih

theorem motion_strict {I : Cell} {x : ℝ} (hx : x ∈ I.inside) :
    StrictMono fun n => run (motion I n) x := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [motion_step]
  exact I.bump_right (motion_inside hx n)

variable {ι : Type} (C : ι → Cell)
  (sep : ∀ i j, i ≠ j → Disjoint (C i).inside (C j).inside)

include sep in
theorem patch_finite (t : Finset ι) (e : ι → ℕ) :
    ∃ g : G, (∀ i ∈ t, ∀ x ∈ (C i).inside, run g x = run (motion (C i) (e i)) x) ∧
      (∀ x, (∀ i ∈ t, x ∉ (C i).inside) → run g x = x) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨g,inside,outside⟩ := ih
    refine ⟨g * motion (C i) (e i),?_,?_⟩
    · intro j hj x hx
      rw [run_mul]
      rcases Finset.mem_insert.mp hj with rfl|h
      · rw [outside x (fun k hk => Set.disjoint_left.mp (sep _ k
          (by rintro rfl; contradiction)) hx)]
      · have ne : j ≠ i := by rintro rfl; contradiction
        rw [inside _ h _ hx]
        exact motion_outside (Set.disjoint_left.mp (sep j i ne) (motion_inside hx _)) _
    · intro x hx
      rw [run_mul,outside x (fun j hj => hx j (Finset.mem_insert_of_mem hj))]
      exact motion_outside (hx i (Finset.mem_insert_self _ _)) _

/-- No ordering of the factors needs to be retained in the counting argument. -/
structure Box [Fintype ι] (m : ℕ) where
  atIndex : (ι → Fin m) → G
  onCell : ∀ e i, ∀ x ∈ (C i).inside,
    run (atIndex e) x = run (motion (C i) (e i).val) x
  offCells : ∀ e x, (∀ i, x ∉ (C i).inside) → run (atIndex e) x = x

variable [Fintype ι] {m : ℕ}

include sep in
theorem box_exists (m : ℕ) : Nonempty (Box C m) := by
  choose g a b using fun e : ι → Fin m =>
    patch_finite C sep Finset.univ (fun i => (e i).val)
  exact ⟨⟨g,fun e i => a e i (Finset.mem_univ i),
    fun e x h => b e x (fun i _ => h i)⟩⟩

namespace Box
variable {C} (B : Box C m)

theorem injective : Function.Injective B.atIndex := by
  intro e f eq
  funext i
  obtain ⟨x,l,r⟩ := exists_between (C i).lt
  have hx : x ∈ (C i).inside := ⟨l,r⟩
  apply Fin.ext
  apply (motion_strict hx).injective
  dsimp only
  rw [← B.onCell e i x hx,← B.onCell f i x hx,eq]

theorem agreement {e f : ι → Fin m} {i : ι} (same : ∀ j, j ≠ i → e j = f j)
    {x : ℝ} (hx : x ∉ (C i).inside) : run (B.atIndex e) x = run (B.atIndex f) x := by
  by_cases h : ∃ j, x ∈ (C j).inside
  · obtain ⟨j,hj⟩ := h
    have ne : j ≠ i := by rintro rfl; contradiction
    rw [B.onCell e j _ hj,B.onCell f j _ hj,same j ne]
  · push Not at h
    rw [B.offCells e _ h,B.offCells f _ h]

theorem difference {e f : ι → Fin m} {i : ι} (same : ∀ j, j ≠ i → e j = f j) :
    Supported (unop ((B.atIndex e)⁻¹ * B.atIndex f)) (C i).inside := by
  intro y move
  let x := run (B.atIndex e)⁻¹ y
  have eq : run (B.atIndex e) x = y := run_cancel' _ _
  have hx : x ∈ (C i).inside := by
    by_contra h
    apply move
    change run ((B.atIndex e)⁻¹ * B.atIndex f) y = y
    rw [run_mul]
    exact (B.agreement same h).symm.trans eq
  rw [← eq,B.onCell e i _ hx]
  exact motion_inside hx _

end Box
end Automaticity.Line

