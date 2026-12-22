import FReal.Slopes
import FReal.Support

noncomputable section
namespace FReal
open Set PaperLib.Thompson.RealLine

def baseBump : F := ((x₀*x₁*x₀⁻¹)*x₁)⁻¹ * (x₁*x₁)

private theorem check_base {x y : ℝ} (h : X (X x) = X (X y - 1) + 1) :
    act baseBump x = y := by
  apply (act ((x₀*x₁*x₀⁻¹)*x₁)).injective
  rw [baseBump,act_mul _ (x₁*x₁),act_cancel]
  simp only [act_mul,act_x₁,act_x₀,act_x₀_inv]
  exact h

theorem base_fixed {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) : act baseBump x = x := by
  apply check_base
  unfold X
  rcases hx with h|h <;> split_ifs <;> linarith

theorem base_formula {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    act baseBump x = intervalX₀ x := by
  obtain ⟨l,r⟩ := hx
  apply check_base
  unfold intervalX₀
  split_ifs <;> unfold X <;> split_ifs <;> linarith

theorem translate_exists (a : ℤ) : ∃ g : F, ∀ t : ℝ, act g t = t+a := by
  induction a using Int.induction_on with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    obtain ⟨g,h⟩ := ih
    exact ⟨x₀*g,fun t => by rw [act_mul,act_x₀,h]; push_cast; ring⟩
  | pred n ih =>
    obtain ⟨g,h⟩ := ih
    exact ⟨x₀⁻¹*g,fun t => by rw [act_mul,act_x₀_inv,h]; push_cast; ring⟩

namespace Cell
variable (I J : Cell)
def point (u : ℝ) := I.left + I.len*u

@[simp] theorem point_zero : I.point 0 = I.left := by simp [point]
@[simp] theorem point_one : I.point 1 = I.right := by
  rw [point,mul_one,← I.length_eq]; ring
theorem point_mono : StrictMono I.point := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_left h I.positive) _
theorem param {x : ℝ} (h : x ∈ I.closed) :
    ∃ u ∈ Icc (0:ℝ) 1, I.point u = x := by
  refine ⟨(x-I.left)/I.len,⟨div_nonneg (sub_nonneg.mpr h.1) I.positive.le,
    (div_le_one I.positive).mpr ?_⟩,?_⟩
  · rw [← I.length_eq]
    linarith [h.2]
  rw [point,mul_div_cancel₀ _ I.positive.ne']
  ring

theorem point_in {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : I.point u ∈ I.closed :=
  ⟨I.point_zero.symm.trans_le (I.point_mono.monotone hu.1),
    (I.point_mono.monotone hu.2).trans_eq I.point_one⟩

/-- A group element realizing the linear chart of a standard cell. -/
theorem chart_exists : ∃ g : F, ∀ u ∈ Icc (0:ℝ) 1, act g u = I.point u := by
  induction I using Cell.rec with
  | mk a n =>
    induction n generalizing a with
    | zero =>
      obtain ⟨g,h⟩ := translate_exists a
      exact ⟨g,fun u _ => by rw [h]; simp [point,left,len,add_comm]⟩
    | succ n ih =>
      obtain ⟨g,h⟩ := ih (a/2)
      by_cases k : a % 2 = 0
      · refine ⟨g*x₁⁻¹,?_⟩
        rintro u ⟨p,q⟩
        have e : Y u = u/2 := by unfold Y; split_ifs <;> linarith
        rw [act_mul,act_x₁_inv,e,h _ ⟨by linarith,by linarith⟩]
        have t : (a:ℝ) = 2*((a/2:ℤ):ℝ) := by exact_mod_cast (show a = 2*(a/2) by omega)
        simp only [point,left,len,pow_succ]
        rw [t]; ring
      · refine ⟨g*(x₁⁻¹*x₀),?_⟩
        rintro u ⟨p,q⟩
        have e : Y (u+1) = (u+1)/2 := by unfold Y; split_ifs <;> linarith
        rw [act_mul,act_mul,act_x₀,act_x₁_inv,e,h _ ⟨by linarith,by linarith⟩]
        have t : (a:ℝ) = 2*((a/2:ℤ):ℝ)+1 := by exact_mod_cast (show a = 2*(a/2)+1 by omega)
        simp only [point,left,len,pow_succ]
        rw [t]; ring

def chartMap : F := I.chart_exists.choose
theorem chart_spec (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    act I.chartMap u = I.point u := I.chart_exists.choose_spec u hu

def bump : F := I.chartMap * baseBump * I.chartMap⁻¹

theorem bump_point (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    act I.bump (I.point u) = I.point (intervalX₀ u) := by
  have hv : intervalX₀ u ∈ Icc (0:ℝ) 1 := by
    obtain ⟨l,r⟩ := hu
    unfold intervalX₀
    split_ifs <;> constructor <;> linarith
  rw [bump,← I.chart_spec u hu,conj_apply,base_formula hu,I.chart_spec _ hv]

theorem bump_fixed {x : ℝ} (hx : x ∉ I.inside) : act I.bump x = x := by
  obtain ⟨u,rfl⟩ := (act I.chartMap).surjective x
  have k : u ≤ 0 ∨ 1 ≤ u := by
    by_contra! p
    apply hx
    have a := (act I.chartMap).strictMono p.1
    have b := (act I.chartMap).strictMono p.2
    rw [I.chart_spec 0 (by constructor <;> norm_num),I.point_zero] at a
    rw [I.chart_spec 1 (by constructor <;> norm_num),I.point_one] at b
    exact ⟨a,b⟩
  rw [bump,conj_apply,base_fixed k]

theorem bump_right {x : ℝ} (hx : x ∈ I.inside) : x < act I.bump x := by
  obtain ⟨u,hu,rfl⟩ := I.param (Ioo_subset_Icc_self hx)
  have l := I.point_mono.lt_iff_lt.mp (I.point_zero.trans_lt hx.1)
  have r := I.point_mono.lt_iff_lt.mp (hx.2.trans_eq I.point_one.symm)
  rw [I.bump_point _ hu]
  apply I.point_mono
  unfold intervalX₀
  split_ifs <;> linarith

theorem bump_support : support I.bump = I.inside := by
  ext x
  exact ⟨fun h => Classical.byContradiction fun k => h (I.bump_fixed k),
    fun h => (I.bump_right h).ne'⟩

theorem bump_ne : I.bump ≠ 1 := by
  obtain ⟨x,hx⟩ := exists_between I.lt
  have h := I.bump_right hx
  intro e
  rw [e,act_one] at h
  exact lt_irrefl _ h

theorem bump_exponent : exponent I.bump I.left = 1 := by
  apply Slope.eq
  refine ⟨I.point (1/4),I.point_zero.symm.trans_lt (I.point_mono (by norm_num)),?_⟩
  rintro y ⟨l,r⟩
  obtain ⟨u,hu,rfl⟩ := I.param ⟨l,r.trans ((I.point_mono.monotone
    (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq I.point_one)⟩
  rw [I.bump_point u hu,I.bump_fixed (show I.left ∉ I.inside by simp [inside]),
    intervalX₀,ite_eq_left (I.point_mono.le_iff_le.mp r),zpow_one]
  unfold point
  ring

theorem affine_point {g : F} (h : AffOn (act g) I.closed) (a : act g I.left = J.left)
    (b : act g I.right = J.right) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    act g (I.point u) = J.point u := by
  rw [I.eq_scale J h a b (I.point_in hu),scale,point,point,add_sub_cancel_left,
    ← mul_assoc,div_mul_cancel₀ _ I.positive.ne']

theorem bump_conj {g : F} (h : AffOn (act g) I.closed) (a : act g I.left = J.left)
    (b : act g I.right = J.right) : g * I.bump * g⁻¹ = J.bump := by
  apply act_ext
  intro x
  obtain ⟨y,rfl⟩ := (act g).surjective x
  rw [conj_apply]
  by_cases k : y ∈ I.inside
  · obtain ⟨u,hu,rfl⟩ := I.param (Ioo_subset_Icc_self k)
    rw [I.bump_point u hu,I.affine_point J h a b u hu,J.bump_point u hu]
    apply I.affine_point J h a b
    obtain ⟨l,r⟩ := hu
    unfold intervalX₀
    split_ifs <;> constructor <;> linarith
  · have e : act g y ∉ J.inside := by
      unfold inside
      rw [← a,← b,mem_Ioo,(act g).lt_iff_lt,(act g).lt_iff_lt]
      exact k
    rw [I.bump_fixed k,J.bump_fixed e]

end Cell

theorem local_element {a b : ℝ} (h : a < b) :
    ∃ g : F, g ≠ 1 ∧ Supported g (Ioo a b) := by
  obtain ⟨I,l,r⟩ := Cell.within h
  refine ⟨I.bump,I.bump_ne,?_⟩
  unfold Supported
  rw [I.bump_support]
  exact Ioo_subset_Ioo l.le r.le
end FReal
