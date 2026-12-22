import Cocycle

/-! The two-sided subdivision of the open unit interval used in
Lemma `p123-amen`. We index its gaps by two copies of ℕ, starting
on each side at the midpoint and going towards the endpoints. -/
noncomputable section
namespace Automaticity.Line
open FReal Set MulOpposite PaperLib.Thompson.RealLine

def gapRadius (k : ℕ) : ℝ := (1/2)^(k+1)

@[simp] theorem gapRadius_zero : gapRadius 0 = 1/2 := by norm_num [gapRadius]
theorem gapRadius_pos (k : ℕ) : 0 < gapRadius k := by unfold gapRadius; positivity
theorem gapRadius_succ (k : ℕ) : gapRadius (k+1) = gapRadius k / 2 := by
  simp [gapRadius,pow_succ]
  ring

theorem gapRadius_strictAnti : StrictAnti gapRadius := by
  apply strictAnti_nat_of_succ_lt
  intro k
  rw [gapRadius_succ]
  linarith [gapRadius_pos k]

theorem gapRadius_le_half (k : ℕ) : gapRadius k ≤ 1/2 := by
  rw [← gapRadius_zero]
  exact gapRadius_strictAnti.antitone (Nat.zero_le k)

theorem exists_gapRadius_lt {t : ℝ} (ht : 0 < t) : ∃ k, gapRadius k < t := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1/2:ℝ) < 1)
  refine ⟨k,?_⟩
  unfold gapRadius
  rw [pow_succ]
  have hp : 0 < (1/2:ℝ)^k := by positivity
  linarith

/-- Choose the half-open gap on the left of the midpoint. -/
theorem lower_band {t : ℝ} (ht : 0 < t) (hhalf : t < 1/2) :
    ∃ k, gapRadius (k+1) ≤ t ∧ t < gapRadius k := by
  have h : ∃ k, gapRadius k ≤ t := by
    obtain ⟨k,hk⟩ := exists_gapRadius_lt ht
    exact ⟨k,hk.le⟩
  have hpos : 0 < Nat.find h := by
    by_contra! hz
    have e := Nat.find_spec h
    rw [show Nat.find h = 0 by omega,gapRadius_zero] at e
    linarith
  refine ⟨Nat.find h - 1, ?_, ?_⟩
  · rw [show Nat.find h - 1 + 1 = Nat.find h by omega]
    exact Nat.find_spec h
  · exact lt_of_not_ge (Nat.find_min h (by omega : Nat.find h - 1 < Nat.find h))

/-- Reflected band, with the opposite half-open convention before reflection. -/
theorem upper_band {t : ℝ} (ht : 0 < t) (hhalf : t ≤ 1/2) :
    ∃ k, gapRadius (k+1) < t ∧ t ≤ gapRadius k := by
  have h := exists_gapRadius_lt ht
  have hpos : 0 < Nat.find h := by
    by_contra! hz
    have e := Nat.find_spec h
    rw [show Nat.find h = 0 by omega,gapRadius_zero] at e
    linarith
  refine ⟨Nat.find h - 1, ?_, ?_⟩
  · rw [show Nat.find h - 1 + 1 = Nat.find h by omega]
    exact Nat.find_spec h
  · exact le_of_not_gt (Nat.find_min h (by omega : Nat.find h - 1 < Nat.find h))

inductive GapIndex where
  | lower (k : ℕ)
  | upper (k : ℕ)
  deriving DecidableEq

namespace GapIndex

def cell : GapIndex → Cell
  | lower k => ⟨1,k+2⟩
  | upper k => ⟨(2:ℤ)^(k+2)-2,k+2⟩

def next : GapIndex → GapIndex
  | lower 0 => upper 0
  | lower (k+1) => lower k
  | upper k => upper (k+1)

def prev : GapIndex → GapIndex
  | lower k => lower (k+1)
  | upper 0 => lower 0
  | upper (k+1) => upper k

@[simp] theorem next_prev (i : GapIndex) : i.prev.next = i := by
  cases i with
  | lower k => rfl
  | upper k => cases k <;> rfl

@[simp] theorem prev_next (i : GapIndex) : i.next.prev = i := by
  cases i with
  | lower k => cases k <;> rfl
  | upper k => rfl

theorem cell_depth (i : GapIndex) : 2 ≤ i.cell.n := by
  cases i <;> simp [cell]

@[simp] theorem lower_left (k : ℕ) : (cell (lower k)).left = gapRadius (k+1) := by
  simp [cell,Cell.left,gapRadius]

@[simp] theorem lower_right (k : ℕ) : (cell (lower k)).right = gapRadius k := by
  simp only [cell,Cell.right,Int.cast_one,gapRadius,div_pow,one_pow,pow_succ]
  ring

@[simp] theorem upper_left (k : ℕ) : (cell (upper k)).left = 1 - gapRadius k := by
  simp only [cell,Cell.left,Int.cast_sub,Int.cast_ofNat,gapRadius,div_pow,one_pow,pow_succ]
  push_cast
  have hp : (2:ℝ)^k ≠ 0 := by positivity
  field_simp

@[simp] theorem upper_right (k : ℕ) : (cell (upper k)).right = 1 - gapRadius (k+1) := by
  simp only [cell,Cell.right,Int.cast_sub,Int.cast_ofNat,gapRadius,div_pow,one_pow,pow_succ]
  push_cast
  have hp : (2:ℝ)^k ≠ 0 := by positivity
  field_simp
  ring

theorem left_pos (i : GapIndex) : 0 < i.cell.left := by
  cases i with
  | lower k => rw [lower_left]; exact gapRadius_pos _
  | upper k => rw [upper_left]; linarith [gapRadius_le_half k]

theorem right_lt_one (i : GapIndex) : i.cell.right < 1 := by
  cases i with
  | lower k => rw [lower_right]; linarith [gapRadius_le_half k]
  | upper k => rw [upper_right]; linarith [gapRadius_pos (k+1)]

theorem closed_inside_unit (i : GapIndex) : i.cell.closed ⊆ Ioo (0:ℝ) 1 := by
  intro x hx
  exact ⟨(left_pos i).trans_le hx.1,hx.2.trans_lt (right_lt_one i)⟩

theorem closed_subset_unit (i : GapIndex) : i.cell.closed ⊆ Icc (0:ℝ) 1 :=
  (closed_inside_unit i).trans Ioo_subset_Icc_self

theorem disjoint {i j : GapIndex} (hne : i ≠ j) : Disjoint i.cell.inside j.cell.inside := by
  rw [Set.disjoint_left]
  intro x hx hy
  cases i with
  | lower a =>
    simp only [Cell.inside,mem_Ioo,lower_left,lower_right] at hx
    cases j with
    | lower b =>
      simp only [Cell.inside,mem_Ioo,lower_left,lower_right] at hy
      have e : a ≠ b := fun h => hne (congrArg lower h)
      rcases lt_or_gt_of_ne e with lt|lt
      · have hb := gapRadius_strictAnti.antitone (show a+1 ≤ b by omega)
        linarith
      · have ha := gapRadius_strictAnti.antitone (show b+1 ≤ a by omega)
        linarith
    | upper b =>
      simp only [Cell.inside,mem_Ioo,upper_left,upper_right] at hy
      linarith [gapRadius_le_half a,gapRadius_le_half b]
  | upper a =>
    simp only [Cell.inside,mem_Ioo,upper_left,upper_right] at hx
    cases j with
    | lower b =>
      simp only [Cell.inside,mem_Ioo,lower_left,lower_right] at hy
      linarith [gapRadius_le_half a,gapRadius_le_half b]
    | upper b =>
      simp only [Cell.inside,mem_Ioo,upper_left,upper_right] at hy
      have e : a ≠ b := fun h => hne (congrArg upper h)
      rcases lt_or_gt_of_ne e with lt|lt
      · have hb := gapRadius_strictAnti.antitone (show a+1 ≤ b by omega)
        linarith
      · have ha := gapRadius_strictAnti.antitone (show b+1 ≤ a by omega)
        linarith

/-- The gaps with their left endpoints cover the whole open parent interval.
This half-open convention ensures a right-hand cell at each subdivision point. -/
theorem halfOpen_cover {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ i : GapIndex, i.cell.left ≤ x ∧ x < i.cell.right := by
  by_cases h : x < 1/2
  · obtain ⟨k,hl,hr⟩ := lower_band hx.1 h
    exact ⟨lower k,by simpa using hl,by simpa using hr⟩
  · obtain ⟨k,hl,hr⟩ := upper_band (show 0 < 1-x by linarith [hx.2])
      (show 1-x ≤ 1/2 by linarith)
    refine ⟨upper k,?_⟩
    rw [upper_left,upper_right]
    constructor <;> linarith

theorem base_lower_succ (k : ℕ) {x : ℝ} (hx : x ∈ (cell (lower (k+1))).closed) :
    run (op baseBump) x = 2*x := by
  change act baseBump x = _
  rw [base_formula (closed_subset_unit _ hx)]
  have hr := hx.2
  rw [lower_right] at hr
  have hb := gapRadius_strictAnti.antitone (show 1 ≤ k+1 by omega)
  rw [gapRadius_succ 0,gapRadius_zero] at hb
  unfold intervalX₀
  rw [ite_eq_left (show x ≤ 1/4 by linarith)]

theorem base_lower_zero {x : ℝ} (hx : x ∈ (cell (lower 0)).closed) :
    run (op baseBump) x = x+1/4 := by
  change act baseBump x = _
  rw [base_formula (closed_subset_unit _ hx)]
  simp only [Cell.closed,mem_Icc,lower_left,lower_right,gapRadius_succ 0,gapRadius_zero] at hx
  unfold intervalX₀
  split_ifs <;> linarith [hx.1,hx.2]

theorem base_upper (k : ℕ) {x : ℝ} (hx : x ∈ (cell (upper k)).closed) :
    run (op baseBump) x = (x+1)/2 := by
  change act baseBump x = _
  rw [base_formula (closed_subset_unit _ hx)]
  have hl := hx.1
  rw [upper_left] at hl
  have h := gapRadius_le_half k
  unfold intervalX₀
  split_ifs <;> linarith

/-- On every normalized gap, the bump is affine and takes it to the
next gap, including the two junctions at 1/4 and 1/2. -/
theorem base_carries (i : GapIndex) : Carries (op baseBump) i.cell i.next.cell := by
  cases i with
  | lower k =>
    cases k with
    | zero =>
      change Carries (op baseBump) (cell (lower 0)) (cell (upper 0))
      refine ⟨⟨1,1/4,by norm_num,?_⟩,?_,?_⟩
      · intro x hx; rw [base_lower_zero hx]; ring
      · rw [base_lower_zero (left_mem_Icc.mpr (cell (lower 0)).lt.le),lower_left,upper_left,
          gapRadius_succ 0,gapRadius_zero]; norm_num
      · rw [base_lower_zero (right_mem_Icc.mpr (cell (lower 0)).lt.le),lower_right,upper_right,
          gapRadius_succ 0,gapRadius_zero]; norm_num
    | succ k =>
      change Carries (op baseBump) (cell (lower (k+1))) (cell (lower k))
      refine ⟨⟨2,0,by norm_num,?_⟩,?_,?_⟩
      · intro x hx; rw [base_lower_succ k hx]; ring
      · rw [base_lower_succ k (left_mem_Icc.mpr (cell (lower (k+1))).lt.le),lower_left,
          lower_left,gapRadius_succ (k+1)]; ring
      · rw [base_lower_succ k (right_mem_Icc.mpr (cell (lower (k+1))).lt.le),lower_right,
          lower_right,gapRadius_succ k]; ring
  | upper k =>
    change Carries (op baseBump) (cell (upper k)) (cell (upper (k+1)))
    refine ⟨⟨1/2,1/2,by norm_num,?_⟩,?_,?_⟩
    · intro x hx; rw [base_upper k hx]; ring
    · rw [base_upper k (left_mem_Icc.mpr (cell (upper k)).lt.le),upper_left,upper_left,
        gapRadius_succ k]; ring
    · rw [base_upper k (right_mem_Icc.mpr (cell (upper k)).lt.le),upper_right,upper_right,
        gapRadius_succ (k+1)]; ring

theorem base_inv_carries (i : GapIndex) : Carries (op baseBump)⁻¹ i.cell i.prev.cell := by
  simpa only [next_prev] using (base_carries i.prev).inv

/-- The spatial successor has its left endpoint at this gap's right endpoint. -/
theorem right_eq_next_left (i : GapIndex) : i.cell.right = i.next.cell.left := by
  cases i with
  | lower k =>
    cases k with
    | zero => norm_num [next]
    | succ k => simp [next]
  | upper k => simp [next]

end GapIndex
end Automaticity.Line
