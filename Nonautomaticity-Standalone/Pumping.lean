import Words
import Excursions

namespace Automaticity
variable {A Q : Type} (M : DFA A Q)

def copies (u : List A) : ℕ → List A
  | 0 => []
  | n+1 => copies u n ++ u

theorem cycle_repeat {q : Q} {u : List A} (hu : M.evalFrom q u = q) (n : ℕ) :
    M.evalFrom q (copies u n) = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, run_append, ih, hu]

def atCut (q : Q) (w : List A) (i : ℕ) := M.evalFrom q (w.take i)

theorem between (q : Q) (w : List A) {i j : ℕ} (h : i ≤ j) :
    M.evalFrom (atCut M q w i) (segment w i j) = atCut M q w j := by
  unfold atCut
  rw [← run_append, split h]

/-- Independent pumping of the two cycles, including zero repetitions. -/
theorem pump_cuts (q : Q) (w : List A) {i j r k : ℕ}
    (ij : i < j) (jr : j ≤ r) (rk : r < k) (kw : k ≤ w.length)
    (e : atCut M q w i = atCut M q w j) (d : atCut M q w r = atCut M q w k) :
    let u := segment w i j
    let b := segment w j r
    let v := segment w r k
    u ≠ [] ∧ v ≠ [] ∧
    w.take i ++ u ++ b ++ v ++ w.drop k = w ∧
    ∀ n m : ℕ, M.evalFrom q (w.take i ++ copies u n ++ b ++ copies v m ++ w.drop k)
      = M.evalFrom q w := by
  dsimp only
  have u : M.evalFrom (atCut M q w i) (segment w i j) = atCut M q w i :=
    (between M q w ij.le).trans e.symm
  have v : M.evalFrom (atCut M q w r) (segment w r k) = atCut M q w r :=
    (between M q w rk.le).trans d.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    simp [segment] at this
    omega
  · intro h
    have := congrArg List.length h
    simp [segment] at this
    omega
  · rw [split ij.le, split jr, split rk.le, List.take_append_drop]
  · intro n m
    rw [run_append, run_append, run_append, run_append]
    change M.evalFrom (M.evalFrom (M.evalFrom
      (M.evalFrom (atCut M q w i) _) _) _) _ = _
    rw [cycle_repeat M u, e, between M q w jr, cycle_repeat M v, d]
    unfold atCut
    rw [← run_append, List.take_append_drop]

theorem pump_excursion [Fintype Q] (q : Q) (w : List A) (y : ℕ → ℤ)
    (step : ∀ j < w.length, y (j+1) ≤ y j + 1 ∧ y j ≤ y (j+1) + 1)
    {c : ℕ} {l : ℤ} (hc : c ≤ w.length) (h0 : y 0 < l) (hm : y w.length < l)
    (peak : l + ↑(Fintype.card Q ^ 2) ≤ y c) :
    ∃ a b : ℤ, ∃ i j r k : ℕ, l ≤ a ∧ a < b ∧ b ≤ y c ∧
      Component y w.length c a i k ∧ Component y w.length c b j r ∧
      i < j ∧ j ≤ r ∧ r < k ∧
      atCut M q w i = atCut M q w j ∧ atCut M q w r = atCut M q w k ∧
      segment w i j ≠ [] ∧ segment w r k ≠ [] ∧
      w.take i ++ segment w i j ++ segment w j r ++ segment w r k ++ w.drop k = w ∧
      ∀ n m, M.evalFrom q (w.take i ++ copies (segment w i j) n ++
        segment w j r ++ copies (segment w r k) m ++ w.drop k) = M.evalFrom q w := by
  obtain ⟨a,b,i,j,r,k,la,ab,bc,o,t,ij,jr,rk,e,d⟩ :=
    paired_cuts (atCut M q w) step hc h0 hm peak
  exact ⟨a,b,i,j,r,k,la,ab,bc,o,t,ij,jr,rk,e,d,
    pump_cuts M q w ij jr rk o.right.le e d⟩

end Automaticity
