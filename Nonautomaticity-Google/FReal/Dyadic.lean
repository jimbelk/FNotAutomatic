import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Dyadic arithmetic on the real line. Depth is used with a proof of dyadicity. -/
noncomputable section
namespace FReal

def Grid (n : ℕ) (x : ℝ) : Prop := ∃ a : ℤ, x * 2^n = a
def Dyadic (x : ℝ) : Prop := ∃ n, Grid n x

open Classical in
def depth (x : ℝ) : ℕ := if h : Dyadic x then Nat.find h else 0

variable {x y : ℝ} {m n : ℕ}

theorem grid_iff : Grid n x ↔ ∃ a : ℤ, x = (a : ℝ) / 2^n := by
  simp only [Grid, eq_div_iff (by positivity : (2:ℝ)^n ≠ 0)]

theorem Grid.mono (h : Grid m x) (hm : m ≤ n) : Grid n x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨a * 2^k, ?_⟩
  push_cast
  rw [pow_add, ← mul_assoc, ha]

theorem Grid.add (h : Grid n x) (k : Grid n y) : Grid n (x+y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b, by rw [add_mul, ha, hb, Int.cast_add]⟩

theorem Grid.neg (h : Grid n x) : Grid n (-x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨-a, by rw [neg_mul, ha, Int.cast_neg]⟩

theorem grid_int (a : ℤ) (n : ℕ) : Grid n a :=
  Grid.mono (m := 0) ⟨a, by simp⟩ (Nat.zero_le _)

theorem Dyadic.grid (h : Dyadic x) : Grid (depth x) x := by
  classical
  rw [depth, dite_eq_left h]
  exact Nat.find_spec h

theorem Dyadic.depth_le (h : Dyadic x) : depth x ≤ n ↔ Grid n x := by
  classical
  refine ⟨h.grid.mono, fun hn => ?_⟩
  rw [depth, dite_eq_left h]
  exact Nat.find_min' h hn

theorem Dyadic.depth_zero (h : Dyadic x) : depth x = 0 ↔ ∃ a : ℤ, x = a := by
  simpa [Grid] using (h.depth_le (n := 0))

theorem Dyadic.neg (h : Dyadic x) : Dyadic (-x) := ⟨_, h.grid.neg⟩

theorem Dyadic.add (h : Dyadic x) (k : Dyadic y) : Dyadic (x+y) :=
  ⟨max (depth x) (depth y), (h.grid.mono (le_max_left _ _)).add (k.grid.mono (le_max_right _ _))⟩

theorem dyadic_int (a : ℤ) : Dyadic a := ⟨0, grid_int a 0⟩

theorem Dyadic.depth_neg (h : Dyadic x) : depth (-x) = depth x := by
  exact le_antisymm (h.neg.depth_le.mpr h.grid.neg)
    (h.depth_le.mpr (by simpa using h.neg.grid.neg))

theorem Dyadic.depth_translate (h : Dyadic x) (a : ℤ) : depth (x+a) = depth x := by
  have k := h.add (dyadic_int a)
  exact le_antisymm (k.depth_le.mpr (h.grid.add (grid_int a _)))
    (h.depth_le.mpr (by simpa using k.grid.add (grid_int a _).neg))

theorem grid_double : Grid n (2*x) ↔ Grid (n+1) x := by
  unfold Grid
  rw [pow_succ, show 2*x*2^n = x*(2^n*2) by ring]

theorem Dyadic.double (h : Dyadic x) : Dyadic (2*x) :=
  ⟨depth x, grid_double.mpr (h.grid.mono (Nat.le_succ _))⟩

theorem Dyadic.half (h : Dyadic x) : Dyadic (x/2) :=
  ⟨depth x + 1, grid_double.mp (by rw [show 2*(x/2) = x by ring]; exact h.grid)⟩

theorem Dyadic.depth_double (h : Dyadic x) : depth (2*x) = depth x - 1 := by
  have a := h.depth_le.mpr (grid_double.mp h.double.grid)
  have b := h.double.depth_le.mpr (grid_double.mpr
    (h.grid.mono (show depth x ≤ depth x - 1 + 1 by omega)))
  omega

theorem Dyadic.depth_half (h : Dyadic x) (hp : 0 < depth x) : depth (x/2) = depth x + 1 := by
  have a := h.half.depth_double
  rw [show 2*(x/2) = x by ring] at a
  omega

theorem countable_dyadic : Set.Countable {x : ℝ | Dyadic x} := by
  apply (Set.countable_range (fun p : ℤ × ℕ => (p.1 : ℝ) / 2^p.2)).mono
  rintro x ⟨n,h⟩
  obtain ⟨a,rfl⟩ := grid_iff.mp h
  exact ⟨(a,n), rfl⟩

theorem finite_grid (n : ℕ) (a b : ℝ) :
    Set.Finite {x : ℝ | x ∈ Set.Icc a b ∧ Grid n x} := by
  let s := Set.Icc ⌊a * (2:ℝ)^n⌋ ⌈b * (2:ℝ)^n⌉
  apply ((Set.finite_Icc _ _ : s.Finite).image (fun z : ℤ => (z : ℝ)/2^n)).subset
  rintro x ⟨⟨ha,hb⟩,k,hk⟩
  refine ⟨k, ⟨?_,?_⟩, ((eq_div_iff (by positivity : (2:ℝ)^n ≠ 0)).mpr hk).symm⟩
  · exact Int.cast_le (R := ℝ) |>.mp ((Int.floor_le _).trans
      ((mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 2^n)).trans_eq hk))
  · exact Int.cast_le (R := ℝ) |>.mp (hk.symm.trans_le
      ((mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 2^n)).trans (Int.le_ceil _)))

end FReal
