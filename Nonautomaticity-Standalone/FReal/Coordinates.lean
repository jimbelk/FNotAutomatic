import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Dyadic coordinates on the real line

The integers correspond to the successive dyadic subdivision points accumulating at
both ends of the open unit interval. Linear interpolation identifies each unit cell
with one standard dyadic interval.

## Conventions

We use PaperLib's binary generators and multiplication `(f * g) t = f (g t)`.
In particular, the first generator sends `t` to `t + 1`. To preserve the action of
a word in the standard generators when translating it into this convention:

* Belk's thesis uses the same maps with left-to-right composition. Reverse the
  order of the letters and keep their exponents.
* Belk–Brown, *Forest diagrams for elements of Thompson's group F*, uses the
  inverse maps with right-to-left composition. Keep the order of the letters
  and negate their exponents.
-/

noncomputable section

namespace PaperLib.Thompson.RealLine

/-- The image of the integer `k` under the change of coordinates. -/
def knot (k : ℤ) : ℝ :=
  if k ≤ 0 then (2 : ℝ) ^ k / 2 else 1 - (2 : ℝ) ^ (-k) / 2

theorem knot_nonpos {k : ℤ} (hk : k ≤ 0) : knot k = (2 : ℝ) ^ k / 2 :=
  by simp [knot, hk]

@[simp] theorem knot_zero : knot 0 = 1 / 2 := by
  rw [knot_nonpos le_rfl, zpow_zero]

theorem knot_nonneg {k : ℤ} (hk : 0 ≤ k) : knot k = 1 - (2 : ℝ) ^ (-k) / 2 := by
  rcases hk.eq_or_lt with h | h
  · subst k
    norm_num
  · simp [knot, not_le.mpr h]

theorem knot_left {k : ℤ} (hk : k < 0) : knot (k + 1) = 2 * knot k := by
  rw [knot_nonpos (by omega : k + 1 ≤ 0), knot_nonpos hk.le,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

theorem knot_right {k : ℤ} (hk : 0 ≤ k) : 1 - knot k = 2 * (1 - knot (k + 1)) := by
  rw [knot_nonneg hk, knot_nonneg (by omega : 0 ≤ k + 1),
    show -(k + 1) = -k + (-1) by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
  ring

theorem knot_strictMono : StrictMono knot := by
  apply strictMono_int_of_lt_succ
  intro k
  rcases lt_or_ge k 0 with hk | hk
  · rw [knot_left hk, knot_nonpos hk.le]
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
  · have h := knot_right hk
    have h' : knot k < 1 := by
      rw [knot_nonneg hk]
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-k)]
    linarith

theorem knot_mem (k : ℤ) : knot k ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases le_total k 0 with hk | hk
  · have h := knot_strictMono.monotone hk
    rw [knot_zero] at h
    refine ⟨?_, by linarith⟩
    rw [knot_nonpos hk]
    exact div_pos (zpow_pos (by norm_num) _) (by norm_num)
  · have h := knot_strictMono.monotone hk
    rw [knot_zero] at h
    refine ⟨by linarith, ?_⟩
    rw [knot_nonneg hk]
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-k)]

/-- Piecewise affine change of coordinates from the line to the open unit interval. -/
def coord (x : ℝ) : ℝ :=
  knot ⌊x⌋ + (x - ↑⌊x⌋) * (knot (⌊x⌋ + 1) - knot ⌊x⌋)

@[simp] theorem coord_int (k : ℤ) : coord k = knot k := by
  simp [coord]

theorem coord_cell {x : ℝ} {k : ℤ} (ha : (k : ℝ) ≤ x) (hb : x ≤ (k : ℝ) + 1) :
    coord x = knot k + (x - k) * (knot (k + 1) - knot k) := by
  rcases hb.eq_or_lt with h | h
  · rw [h, ← Int.cast_one (R := ℝ), ← Int.cast_add, coord_int, Int.cast_add, Int.cast_one]
    ring
  · unfold coord
    rw [Int.floor_eq_iff.mpr ⟨ha, h⟩]

theorem coord_bounds (x : ℝ) : knot ⌊x⌋ ≤ coord x ∧ coord x < knot (⌊x⌋ + 1) := by
  have hd := sub_pos.mpr (knot_strictMono (show ⌊x⌋ < ⌊x⌋ + 1 by omega))
  unfold coord
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (Int.floor_le x)) hd.le)
  · have h : x - ↑⌊x⌋ < (1 : ℝ) := by linarith [Int.lt_floor_add_one x]
    linarith [mul_lt_mul_of_pos_right h hd]

theorem coord_strictMono : StrictMono coord := by
  intro x y h
  rcases (Int.floor_mono h.le).eq_or_lt with he | hl
  · unfold coord
    rw [he]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right h _)
      (sub_pos.mpr (knot_strictMono (by omega)))) _
  · exact (coord_bounds x).2.trans_le
      ((knot_strictMono.monotone (by omega : ⌊x⌋ + 1 ≤ ⌊y⌋)).trans (coord_bounds y).1)

theorem coord_mem (x : ℝ) : coord x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(knot_mem _).1.trans_le (coord_bounds x).1, (coord_bounds x).2.trans (knot_mem _).2⟩

/-- The half-open images of the unit cells cover the open interval. -/
theorem exists_cell {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k : ℤ, knot k ≤ y ∧ y < knot (k + 1) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hy.1 (sub_pos.mpr hy.2))
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg] at hn
  have hl : knot (-(n : ℤ)) ≤ y := by
    rw [knot_nonpos (by omega)]
    linarith [lt_of_lt_of_le hn (min_le_left _ _), hy.1]
  have hu : y < knot (n : ℤ) := by
    rw [knot_nonneg (by omega)]
    linarith [lt_of_lt_of_le hn (min_le_right _ _), hy.2]
  have hb : ∃ b : ℤ, ∀ z : ℤ, knot z ≤ y → z ≤ b := by
    exact ⟨n, fun z hz => (knot_strictMono.lt_iff_lt.mp (hz.trans_lt hu)).le⟩
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => knot z ≤ y) hb ⟨_, hl⟩
  refine ⟨k, hk, lt_of_not_ge fun h => ?_⟩
  have := hmax (k + 1) h
  omega

theorem exists_coord {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) : ∃ x, coord x = y := by
  obtain ⟨k, hl, hu⟩ := exists_cell hy
  have hd := sub_pos.mpr (knot_strictMono (show k < k + 1 by omega))
  have h₀ := div_nonneg (sub_nonneg.mpr hl) hd.le
  have h₁ : (y - knot k) / (knot (k + 1) - knot k) < 1 :=
    (div_lt_one hd).mpr (by linarith)
  refine ⟨(k : ℝ) + (y - knot k) / (knot (k + 1) - knot k), ?_⟩
  rw [coord_cell (k := k) (by linarith) (by linarith), add_sub_cancel_left,
    div_mul_cancel₀ _ hd.ne']
  linarith

/-- The increasing dyadic parametrization of the open interval. -/
def coordOrderIso : ℝ ≃o Set.Ioo (0 : ℝ) 1 := by
  let f : ℝ → Set.Ioo (0 : ℝ) 1 := fun x => ⟨coord x, coord_mem x⟩
  have hm : StrictMono f := fun _ _ h => coord_strictMono h
  refine hm.orderIsoOfSurjective f ?_
  intro y
  obtain ⟨x, hx⟩ := exists_coord y.property
  exact ⟨x, Subtype.ext hx⟩

/-- The change of coordinates as a homeomorphism. -/
def ψ : ℝ ≃ₜ Set.Ioo (0 : ℝ) 1 := coordOrderIso.toHomeomorph

@[simp] theorem coe_ψ (x : ℝ) : (ψ x : ℝ) = coord x := rfl

/-- A unit translation doubles the interval coordinate on the left tail. -/
theorem coord_add_one_left {x : ℝ} (hx : x ≤ -1) : coord (x + 1) = 2 * coord x := by
  let k := ⌊x⌋
  have ha : (k : ℝ) ≤ x := Int.floor_le x
  have hb : x ≤ (k : ℝ) + 1 := (Int.lt_floor_add_one x).le
  by_cases he : x = -1
  · subst x
    have ht := knot_left (show (-1 : ℤ) < 0 by decide)
    rw [neg_add_cancel, show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num,
      show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, coord_int, coord_int]
    simpa only [neg_add_cancel] using ht
  have hk : (k : ℝ) < -1 := ha.trans_lt (lt_of_le_of_ne hx he)
  have hi : k < -1 := by exact_mod_cast hk
  have ha' : ((k + 1 : ℤ) : ℝ) ≤ x + 1 := by push_cast; linarith
  have hb' : x + 1 ≤ ((k + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
  rw [coord_cell ha' hb', coord_cell ha hb, knot_left (by omega : k + 1 < 0),
    knot_left (by omega : k < 0)]
  push_cast
  ring

/-- A unit translation halves the distance to the right endpoint on the right tail. -/
theorem coord_add_one_right {x : ℝ} (hx : 0 ≤ x) :
    1 - coord x = 2 * (1 - coord (x + 1)) := by
  let k := ⌊x⌋
  have ha : (k : ℝ) ≤ x := Int.floor_le x
  have hb : x ≤ (k : ℝ) + 1 := (Int.lt_floor_add_one x).le
  have hi : 0 ≤ k := Int.floor_nonneg.mpr hx
  have ha' : ((k + 1 : ℤ) : ℝ) ≤ x + 1 := by push_cast; linarith
  have hb' : x + 1 ≤ ((k + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
  rw [coord_cell ha' hb', coord_cell ha hb]
  push_cast
  have h₁ : knot k = 2 * knot (k + 1) - 1 := by linarith [knot_right hi]
  have h₂ : knot (k + 1) = 2 * knot (k + 1 + 1) - 1 := by
    linarith [knot_right (by omega : 0 ≤ k + 1)]
  rw [h₁, h₂]
  ring

/-- Interval formula for the binary PaperLib generator `xGen 0`.
The prefix substitutions are 00 ↦ 0, 01 ↦ 10, and 1 ↦ 11. -/
def intervalX₀ (u : ℝ) : ℝ :=
  if u ≤ 1 / 4 then 2 * u else if u ≤ 1 / 2 then u + 1 / 4 else (u + 1) / 2

/-- Translation by one corresponds to the interval generator in PaperLib's convention. -/
theorem coord_add_one (x : ℝ) : coord (x + 1) = intervalX₀ (coord x) := by
  have h₀ : coord 0 = 1 / 2 := by simpa using (coord_int 0).trans knot_zero
  have hm : coord (-1) = 1 / 4 := by
    have h := coord_add_one_left (x := -1) le_rfl
    rw [neg_add_cancel, h₀] at h
    linarith
  unfold intervalX₀
  split
  next h =>
    exact coord_add_one_left (coord_strictMono.le_iff_le.mp (h.trans hm.ge))
  next h =>
    have hx : -1 < x := coord_strictMono.lt_iff_lt.mp (hm.trans_lt (lt_of_not_ge h))
    split
    next h' =>
      have hu := coord_strictMono.le_iff_le.mp (h'.trans h₀.ge)
      rw [coord_cell (k := 0) (by push_cast; linarith) (by push_cast; linarith),
        coord_cell (k := -1) (by push_cast; linarith) (by push_cast; linarith)]
      norm_num [knot]
      ring
    next h' =>
      have hu : 0 < x := coord_strictMono.lt_iff_lt.mp (h₀.trans_lt (lt_of_not_ge h'))
      linarith [coord_add_one_right hu.le]

end PaperLib.Thompson.RealLine
