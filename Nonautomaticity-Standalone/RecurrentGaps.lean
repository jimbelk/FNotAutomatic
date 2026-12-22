import DepthReturns

/-! Section 4. A nonrecurrent dyadic lies in a gap whose endpoints
return to the integers together. The initial prefix may have breaks. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal

def RecurrentGap (w : ℕ → S) (a c : ℝ) : Prop :=
  a ∈ recurrentInputs w ∧ c ∈ recurrentInputs w ∧ a < c ∧
    ∀ x ∈ Ioo a c, x ∉ recurrentInputs w

def GapChart (w : ℕ → S) (a c : ℝ) : Prop :=
  ∃ (n : ℕ) (I : Cell), rayValue w a n = I.left ∧ rayValue w c n = I.right ∧
    ∀ i ≥ n, ∃ J, Carries ((rayElement w n)⁻¹ * rayElement w i) I J

variable {w : ℕ → S} {a c u v t : ℝ}

theorem GapChart.no_recurrent_interior (chart : GapChart w a c) :
    ∀ x ∈ Ioo a c, x ∉ recurrentInputs w := by
  obtain ⟨n,I,ha,hc,tiles⟩ := chart
  rintro x hx ⟨_,visits⟩
  have inside : rayValue w x n ∈ I.inside :=
    ⟨ha.symm.trans_lt (rayValue_strictMono w n hx.1),
      (rayValue_strictMono w n hx.2).trans_eq hc⟩
  obtain ⟨i,hi,z,hz⟩ := frequently_atTop.mp visits n
  obtain ⟨J,carries⟩ := tiles i hi
  have h := carries.interior inside
  rw [ray_transfer,hz] at h
  exact J.no_grid h (grid_int z _)

theorem endpoints_at_return {n i : ℕ} {I J : Cell}
    (ha : rayValue w a n = I.left) (hc : rayValue w c n = I.right)
    (carry : Carries ((rayElement w n)⁻¹ * rayElement w i) I J) (zero : J.n = 0) :
    (∃ z : ℤ, rayValue w a i = z) ∧ (∃ z : ℤ, rayValue w c i = z) := by
  have l := carry.left
  have r := carry.right
  rw [← ha,ray_transfer] at l
  rw [← hc,ray_transfer] at r
  rw [l,r]
  exact ⟨J.left_dyadic.depth_zero.mp (Nat.eq_zero_of_le_zero
           ((J.left_dyadic.depth_le.mpr J.left_grid).trans_eq zero)),
         J.right_dyadic.depth_zero.mp (Nat.eq_zero_of_le_zero
           ((J.right_dyadic.depth_le.mpr J.right_grid).trans_eq zero))⟩

theorem bracket_nonrecurrent (fin : FiniteDyadicTrajectories w) (ht : Dyadic t)
    (nr : t ∉ recurrentInputs w) :
    ∃ a c, t ∈ Ioo a c ∧ RecurrentGap w a c ∧ GapChart w a c := by
  obtain ⟨n,posD,low,back⟩ := depth_return_start fin ht nr
  let m := ⌊rayValue w t n⌋
  let I := unitCell m
  have start : rayValue w t n ∈ (unitCell m).inside := by
    rw [unit_inside]
    refine ⟨lt_of_le_of_ne' (Int.floor_le _) ?_,Int.lt_floor_add_one _⟩
    exact fun eq => (Nat.ne_of_gt posD) ((rayValue_dyadic w ht n).depth_zero.mpr ⟨m,eq⟩)
  let a := run (rayElement w n)⁻¹ I.left
  let c := run (rayElement w n)⁻¹ I.right
  have ha : rayValue w a n = I.left := run_cancel' _ _
  have hc : rayValue w c n = I.right := run_cancel' _ _
  have atc : t ∈ Ioo a c :=
    ⟨(rayValue_strictMono w n).lt_iff_lt.mp (ha.trans_lt start.1),
      (rayValue_strictMono w n).lt_iff_lt.mp (start.2.trans_eq hc.symm)⟩
  have chart : GapChart w a c := by
    refine ⟨n,I,ha,hc,?_⟩
    intro i hi
    obtain ⟨J,H,_⟩ := ray_tile ht m start low hi
    exact ⟨J,H⟩
  have returns : ∃ᶠ i in atTop, (∃ z : ℤ, rayValue w a i = z) ∧
      (∃ z : ℤ, rayValue w c i = z) := by
    refine (back.and_eventually (eventually_ge_atTop n)).mono ?_
    rintro i ⟨eq,hi⟩
    obtain ⟨J,H,d⟩ := ray_tile ht m start low hi
    exact endpoints_at_return ha hc H (by omega)
  have ra : a ∈ recurrentInputs w :=
    ⟨run_dyadic I.left_dyadic _,returns.mono fun _ h => h.1⟩
  have rc : c ∈ recurrentInputs w :=
    ⟨run_dyadic I.right_dyadic _,returns.mono fun _ h => h.2⟩
  exact ⟨a,c,atc,⟨ra,rc,atc.1.trans atc.2,chart.no_recurrent_interior⟩,chart⟩

theorem RecurrentGap.unique (g : RecurrentGap w a c) (h : RecurrentGap w u v)
    (gt : t ∈ Ioo a c) (ht : t ∈ Ioo u v) : u = a ∧ v = c := by
  constructor
  · exact le_antisymm
      (le_of_not_gt fun e => g.2.2.2 u ⟨e,ht.1.trans gt.2⟩ h.1)
      (le_of_not_gt fun e => h.2.2.2 a ⟨e,gt.1.trans ht.2⟩ g.1)
  · exact le_antisymm
      (le_of_not_gt fun e => h.2.2.2 c ⟨ht.1.trans gt.2,e⟩ g.2.1)
      (le_of_not_gt fun e => g.2.2.2 v ⟨gt.1.trans ht.2,e⟩ h.2.1)

theorem RecurrentGap.chart (g : RecurrentGap w a c) (fin : FiniteDyadicTrajectories w) :
    GapChart w a c := by
  obtain ⟨t,ht,inside⟩ := dense_dyadic.exists_between g.2.2.1
  obtain ⟨u,v,it,other,chart⟩ := bracket_nonrecurrent fin ht (g.2.2.2 t inside)
  obtain ⟨rfl,rfl⟩ := g.unique other inside it
  exact chart

theorem recurrentInputs_unbounded (fin : FiniteDyadicTrajectories w) :
    ¬ BddBelow (recurrentInputs w) ∧ ¬ BddAbove (recurrentInputs w) := by
  constructor
  · apply not_bddBelow_iff.mpr
    intro x
    obtain ⟨z,hz⟩ := exists_int_lt x
    by_cases hr : (z : ℝ) ∈ recurrentInputs w
    · exact ⟨_,hr,hz⟩
    obtain ⟨a,_,it,g,_⟩ := bracket_nonrecurrent fin (int_dyadic z) hr
    exact ⟨a,g.1,it.1.trans hz⟩
  · apply not_bddAbove_iff.mpr
    intro x
    obtain ⟨z,hz⟩ := exists_int_gt x
    by_cases hr : (z : ℝ) ∈ recurrentInputs w
    · exact ⟨_,hr,hz⟩
    obtain ⟨_,c,it,g,_⟩ := bracket_nonrecurrent fin (int_dyadic z) hr
    exact ⟨c,g.2.1,hz.trans it.2⟩

end Automaticity.Line
