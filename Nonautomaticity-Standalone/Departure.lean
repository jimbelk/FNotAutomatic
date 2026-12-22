import WordBalls
import Mathlib.Data.Nat.Dist

namespace Automaticity
variable {A G Q : Type} [Group G] (v : A → G)

/-- The monotone departure bound in the paper, uniform over all accepted paths.
The absolute difference of indices is written as Nat.dist. -/
theorem regular_departure [Finite A] (ι : A → A) (hi : ∀ a, v (ι a) = (v a)⁻¹)
    {L : Language A} (hn : RegularNormal v L) :
    ∃ D : ℕ → ℕ, Monotone D ∧ ∀ w ∈ L, ∀ i ≤ w.length, ∀ j ≤ w.length, ∀ k,
      wordBall v ((vertex v w i)⁻¹ * vertex v w j) k → Nat.dist i j ≤ D k := by
  classical
  obtain ⟨⟨Q,inst,M,rfl⟩,h⟩ := hn
  have ex (k : ℕ) := segment_departure v M h (wordBall_finite v k)
  choose d hd using ex
  let D (k : ℕ) := (Finset.range (k+1)).sup d
  have bound (k : ℕ) : d k ≤ D k := Finset.le_sup (f := d) (Finset.mem_range.mpr (by omega))
  refine ⟨D, ?_, ?_⟩
  · intro m n mn
    exact Finset.sup_le fun i hi' => Finset.le_sup (f := d)
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi') (Nat.succ_le_succ mn)))
  · intro w hw i iw j jw k b
    apply le_trans _ (bound k)
    rcases le_total i j with ij | ji
    · have z := hd k w hw i j ij jw b
      unfold Nat.dist
      omega
    · have c := wordBall_symm v ι hi _ _ b
      rw [mul_inv_rev, inv_inv] at c
      have z := hd k w hw j i ji iw c
      unfold Nat.dist
      omega
end Automaticity
