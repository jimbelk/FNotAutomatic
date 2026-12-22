import LineWords

/-! Excursion predicates for the finite-automaton construction. -/
noncomputable section
namespace Automaticity.Line
open FReal

def Excursion (N : ℕ) (w : Word) : Prop :=
  ∀ x : ℝ, Dyadic x → ∀ i ≤ w.length,
    depth (pos w x i) ≤ max (depth x) (depth (run (ev w) x)) + N ∧
    |pos w x i| ≤ max |x| |run (ev w) x| + (N:ℝ) + 4

theorem reversed_position (w : Word) (x : ℝ) (i : ℕ) :
    pos (invWord flipLetter w) (run (ev w) x) i = pos w x (w.length-i) := by
  unfold pos
  rw [← run_mul,ev,reverse_vertex letter flipLetter flip_value]

theorem reverse_excursion (N : ℕ) (w : Word) (p : Excursion N w) :
    Excursion N (invWord flipLetter w) := by
  intro y dy i _
  let x := run (ev w)⁻¹ y
  have dx : Dyadic x := run_dyadic dy _
  have h := p x dx (w.length-i) (Nat.sub_le _ _)
  have f : run (ev w) x = y := run_cancel' _ _
  have r := reversed_position w x i
  rw [f] at h r
  have t : run (ev (invWord flipLetter w)) y = x := by
    rw [ev,val_invWord letter flipLetter flip_value]
  rw [r,t,max_comm (depth y),max_comm |y|]
  exact h

theorem depth_peak {w : Word} {x : ℝ} {c N : ℕ}
    (bad : max (depth x) (depth (run (ev w) x)) + N < depth (pos w x c)) :
    ∃ l : ℤ, (depth (pos w x 0) : ℤ) < l ∧ (depth (pos w x w.length) : ℤ) < l ∧
      l + ↑N ≤ (depth (pos w x c) : ℤ) := by
  rw [pos_zero,pos_end]
  exact ⟨(depth (pos w x c) : ℤ) - N,by omega,by omega,by omega⟩

theorem excursion_failure {N : ℕ} {w : Word} (bad : ¬ Excursion N w) :
    ∃ x, Dyadic x ∧ ∃ c ≤ w.length,
      max (depth x) (depth (run (ev w) x)) + N < depth (pos w x c) ∨
      max |x| |run (ev w) x| + (N:ℝ) + 4 < |pos w x c| := by
  by_contra! h
  exact bad (fun x dx c hc => h x dx c hc)

end Automaticity.Line

