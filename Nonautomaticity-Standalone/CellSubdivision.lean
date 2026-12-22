import UnitGaps

/-! Affine copies of the normalized gaps in any standard dyadic cell. -/
noncomputable section
namespace Automaticity.Line
open FReal Set MulOpposite

/-- Copy the normalized cell K into the linear chart of I. Its endpoints
are proved below to be I.point K.left and I.point K.right. -/
def refineCell (I K : Cell) : Cell := ⟨I.a * (2:ℤ)^K.n + K.a,I.n+K.n⟩

theorem refineCell_left (I K : Cell) : (refineCell I K).left = I.point K.left := by
  simp only [refineCell,Cell.left,Cell.point,Cell.len,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,pow_add]
  have hi : (2:ℝ)^I.n ≠ 0 := by positivity
  have hk : (2:ℝ)^K.n ≠ 0 := by positivity
  field_simp

theorem refineCell_right (I K : Cell) : (refineCell I K).right = I.point K.right := by
  simp only [refineCell,Cell.right,Cell.point,Cell.len,Cell.left,Int.cast_add,Int.cast_mul,
    Int.cast_pow,Int.cast_ofNat,pow_add]
  have hi : (2:ℝ)^I.n ≠ 0 := by positivity
  have hk : (2:ℝ)^K.n ≠ 0 := by positivity
  field_simp
  ring

def childCell (I : Cell) (i : GapIndex) : Cell := refineCell I i.cell

@[simp] theorem childCell_left (I : Cell) (i : GapIndex) :
    (childCell I i).left = I.point i.cell.left := refineCell_left I _

@[simp] theorem childCell_right (I : Cell) (i : GapIndex) :
    (childCell I i).right = I.point i.cell.right := refineCell_right I _

theorem childCell_depth (I : Cell) (i : GapIndex) : I.n+2 ≤ (childCell I i).n := by
  change I.n+2 ≤ I.n+i.cell.n
  have h := i.cell_depth
  omega

/-- The entire closed child is strictly inside the parent. -/
theorem childCell_closed_inside (I : Cell) (i : GapIndex) :
    (childCell I i).closed ⊆ I.inside := by
  intro x hx
  have hl := I.point_mono i.left_pos
  have hr := I.point_mono i.right_lt_one
  rw [I.point_zero,← childCell_left] at hl
  rw [I.point_one,← childCell_right] at hr
  exact ⟨hl.trans_le hx.1,hx.2.trans_lt hr⟩

theorem childCell_closed_subset (I : Cell) (i : GapIndex) :
    (childCell I i).closed ⊆ I.closed :=
  (childCell_closed_inside I i).trans Ioo_subset_Icc_self

theorem childCell_inside_subset (I : Cell) (i : GapIndex) :
    (childCell I i).inside ⊆ I.inside :=
  Ioo_subset_Icc_self.trans (childCell_closed_inside I i)

/-- Affine transport of disjointness of the normalized gaps. -/
theorem childCell_disjoint (I : Cell) {i j : GapIndex} (hne : i ≠ j) :
    Disjoint (childCell I i).inside (childCell I j).inside := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨u,hu,rfl⟩ := I.param ((childCell_closed_subset I i) (Ioo_subset_Icc_self hx))
  have hi : u ∈ i.cell.inside := by
    constructor
    · apply I.point_mono.lt_iff_lt.mp
      simpa only [childCell_left] using hx.1
    · apply I.point_mono.lt_iff_lt.mp
      simpa only [childCell_right] using hx.2
  have hj : u ∈ j.cell.inside := by
    constructor
    · apply I.point_mono.lt_iff_lt.mp
      simpa only [childCell_left] using hy.1
    · apply I.point_mono.lt_iff_lt.mp
      simpa only [childCell_right] using hy.2
  exact Set.disjoint_left.mp (GapIndex.disjoint hne) hi hj

/-- Every interior point belongs to exactly the required sort of half-open
child interval, in particular a newly exposed point is a left endpoint. -/
theorem childCell_halfOpen_cover (I : Cell) {x : ℝ} (hx : x ∈ I.inside) :
    ∃ i : GapIndex, (childCell I i).left ≤ x ∧ x < (childCell I i).right := by
  obtain ⟨u,hu,rfl⟩ := I.param (Ioo_subset_Icc_self hx)
  have hl := I.point_mono.lt_iff_lt.mp (I.point_zero.trans_lt hx.1)
  have hr := I.point_mono.lt_iff_lt.mp (hx.2.trans_eq I.point_one.symm)
  obtain ⟨i,hi,hj⟩ := GapIndex.halfOpen_cover ⟨hl,hr⟩
  refine ⟨i,?_,?_⟩
  · rw [childCell_left]; exact I.point_mono.monotone hi
  · rw [childCell_right]; exact I.point_mono hj

theorem chart_carries_child (I : Cell) (i : GapIndex) :
    Carries (op I.chartMap) i.cell (childCell I i) := by
  refine ⟨⟨I.len,I.left,I.positive,?_⟩,?_,?_⟩
  · intro x hx
    change act I.chartMap x = _
    rw [I.chart_spec x (i.closed_subset_unit hx)]
    unfold Cell.point
    ring
  · change act I.chartMap i.cell.left = _
    rw [I.chart_spec _ (i.closed_subset_unit (left_mem_Icc.mpr i.cell.lt.le)),childCell_left]
  · change act I.chartMap i.cell.right = _
    rw [I.chart_spec _ (i.closed_subset_unit (right_mem_Icc.mpr i.cell.lt.le)),childCell_right]

/-- Any affine carrying of the parent takes corresponding children to
one another, with their normalized gap index unchanged. -/
theorem carries_child {g : G} {I J : Cell} (p : Carries g I J) (i : GapIndex) :
    Carries g (childCell I i) (childCell J i) := by
  refine ⟨p.affine.restrict (childCell_closed_subset I i),?_,?_⟩
  · rw [childCell_left,childCell_left]
    exact I.affine_point J p.affine p.left p.right _
      (i.closed_subset_unit (left_mem_Icc.mpr i.cell.lt.le))
  · rw [childCell_right,childCell_right]
    exact I.affine_point J p.affine p.left p.right _
      (i.closed_subset_unit (right_mem_Icc.mpr i.cell.lt.le))

/-- The parent bump moves its normalized gaps by the explicit permutation. -/
theorem bump_carries_child_next (I : Cell) (i : GapIndex) :
    Carries (op I.bump) (childCell I i) (childCell I i.next) := by
  have p := ((chart_carries_child I i).inv.mul (GapIndex.base_carries i)).mul
    (chart_carries_child I i.next)
  simpa only [Cell.bump,op_mul,op_inv,mul_assoc] using p

theorem bump_carries_child_prev (I : Cell) (i : GapIndex) :
    Carries (op I.bump)⁻¹ (childCell I i) (childCell I i.prev) := by
  simpa only [GapIndex.next_prev] using (bump_carries_child_next I i.prev).inv

theorem childCell_right_next (I : Cell) (i : GapIndex) :
    (childCell I i).right = (childCell I i.next).left := by
  rw [childCell_right,childCell_left,i.right_eq_next_left]

theorem childCell_left_not_inside (I : Cell) (i j : GapIndex) :
    (childCell I i).left ∉ (childCell I j).inside := by
  intro hx
  by_cases e : i = j
  · subst j
    exact (lt_irrefl _) hx.1
  · obtain ⟨x,hl,hr⟩ := exists_between (lt_min (childCell I i).lt hx.2)
    exact Set.disjoint_left.mp (childCell_disjoint I e)
      ⟨hl,hr.trans_le (min_le_left _ _)⟩ ⟨hx.1.trans hl,hr.trans_le (min_le_right _ _)⟩

theorem child_midpoint (I : Cell) : (childCell I (GapIndex.upper 0)).left = I.point (1/2) := by
  rw [childCell_left,GapIndex.upper_left,gapRadius_zero]
  congr 1
  norm_num

theorem bump_pow_midpoint_upper (I : Cell) (k : ℕ) :
    run ((op I.bump)^k) (I.point (1/2)) = (childCell I (GapIndex.upper k)).left := by
  induction k with
  | zero => rw [pow_zero,run_one,child_midpoint]
  | succ k ih =>
    rw [pow_succ,run_mul,ih]
    exact (bump_carries_child_next I (GapIndex.upper k)).left

theorem bump_inv_pow_midpoint_lower (I : Cell) (k : ℕ) :
    run ((op I.bump)⁻¹^(k+1)) (I.point (1/2)) = (childCell I (GapIndex.lower k)).left := by
  induction k with
  | zero =>
    rw [Nat.zero_add,pow_one,← child_midpoint]
    exact (bump_carries_child_prev I (GapIndex.upper 0)).left
  | succ k ih =>
    rw [pow_succ,run_mul,ih]
    exact (bump_carries_child_prev I (GapIndex.lower k)).left

/-- The two-sided orbit of the midpoint under the parent bump. -/
def midpointOrbit (I : Cell) : Set ℝ :=
  {x | (∃ k : ℕ, run ((op I.bump)^k) (I.point (1/2)) = x) ∨
       (∃ k : ℕ, run ((op I.bump)⁻¹^k) (I.point (1/2)) = x)}

theorem midpointOrbit_eq_child_left (I : Cell) :
    midpointOrbit I = range (fun i : GapIndex => (childCell I i).left) := by
  ext x
  constructor
  · rintro (⟨k,rfl⟩|⟨k,rfl⟩)
    · exact ⟨GapIndex.upper k,(bump_pow_midpoint_upper I k).symm⟩
    · cases k with
      | zero => exact ⟨GapIndex.upper 0,by simp only [pow_zero,run_one,child_midpoint]⟩
      | succ k => exact ⟨GapIndex.lower k,(bump_inv_pow_midpoint_lower I k).symm⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | lower k => exact Or.inr ⟨k+1,bump_inv_pow_midpoint_lower I k⟩
    | upper k => exact Or.inl ⟨k,bump_pow_midpoint_upper I k⟩

/-- The exact normalized orbit described in the manuscript, transported
into I: the points 2⁻ᵏ and 1−2⁻ᵏ for k≥1. -/
theorem midpointOrbit_eq_radii (I : Cell) : midpointOrbit I =
    range (fun k : ℕ => I.point (gapRadius k)) ∪
    range (fun k : ℕ => I.point (1-gapRadius k)) := by
  rw [midpointOrbit_eq_child_left]
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | lower k => exact Or.inl ⟨k+1,by simp only [childCell_left,GapIndex.lower_left]⟩
    | upper k => exact Or.inr ⟨k,by simp only [childCell_left,GapIndex.upper_left]⟩
  · rintro (⟨k,rfl⟩|⟨k,rfl⟩)
    · cases k with
      | zero => exact ⟨GapIndex.upper 0,by simp only [child_midpoint,gapRadius_zero]⟩
      | succ k => exact ⟨GapIndex.lower k,by simp only [childCell_left,GapIndex.lower_left]⟩
    · exact ⟨GapIndex.upper k,by simp only [childCell_left,GapIndex.upper_left]⟩

/-- The children really are the gaps between consecutive midpoint orbit
points: their endpoints lie in the orbit, their interiors avoid it. -/
theorem childCell_gap (I : Cell) (i : GapIndex) :
    (childCell I i).left ∈ midpointOrbit I ∧ (childCell I i).right ∈ midpointOrbit I ∧
    Disjoint (childCell I i).inside (midpointOrbit I) := by
  rw [midpointOrbit_eq_child_left]
  refine ⟨⟨i,rfl⟩,⟨i.next,(childCell_right_next I i).symm⟩,?_⟩
  rw [Set.disjoint_left]
  rintro x hx ⟨j,rfl⟩
  exact childCell_left_not_inside I j i hx

theorem midpointOrbit_iff_not_child_interior (I : Cell) {x : ℝ} (hx : x ∈ I.inside) :
    x ∈ midpointOrbit I ↔ ¬ ∃ i : GapIndex, x ∈ (childCell I i).inside := by
  rw [midpointOrbit_eq_child_left]
  constructor
  · rintro ⟨j,rfl⟩ ⟨i,hi⟩
    exact childCell_left_not_inside I j i hi
  · intro hn
    obtain ⟨i,hl,hr⟩ := childCell_halfOpen_cover I hx
    refine ⟨i,?_⟩
    by_contra he
    exact hn ⟨i,lt_of_le_of_ne hl he,hr⟩

/-- A bump fixes all children of another parent with disjoint interior,
including their endpoints. -/
theorem bump_carries_other_child {I J : Cell} (h : Disjoint I.inside J.inside) (i : GapIndex) :
    Carries (op I.bump) (childCell J i) (childCell J i) := by
  have f : ∀ x ∈ (childCell J i).closed, run (op I.bump) x = x := by
    intro x hx
    exact I.bump_fixed (fun hi => Set.disjoint_left.mp h hi (childCell_closed_inside J i hx))
  refine ⟨⟨1,0,one_pos,?_⟩,f _ (left_mem_Icc.mpr (childCell J i).lt.le),
    f _ (right_mem_Icc.mpr (childCell J i).lt.le)⟩
  intro x hx
  simpa using f x hx

/-- Conjugation of the parent bump in the paper's right-action convention. -/
theorem carries_bump_conj {g : G} {I J : Cell} (p : Carries g I J) :
    g⁻¹ * op I.bump * g = op J.bump := by
  apply unop_injective
  change unop g * (I.bump * (unop g)⁻¹) = J.bump
  rw [← mul_assoc]
  exact I.bump_conj J p.affine p.left p.right

theorem bump_commute_of_disjoint {I J : Cell} (h : Disjoint I.inside J.inside) :
    Commute (op I.bump) (op J.bump) := by
  have h' : Disjoint (support I.bump) (support J.bump) := by
    rw [I.bump_support,J.bump_support]
    exact h
  apply unop_injective
  exact (commute_disjoint h').eq.symm

/-- Fixer furnished by a cell at its left endpoint. -/
theorem bump_fixes_left (I : Cell) : run (op I.bump) I.left = I.left := by
  exact I.bump_fixed (by simp [Cell.inside])

theorem bump_left_exponent (I : Cell) : exponent (unop (op I.bump)) I.left = 1 :=
  I.bump_exponent

end Automaticity.Line
