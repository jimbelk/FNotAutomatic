import FReal.Breaks
import FReal.Slopes

noncomputable section
namespace FReal

def shift : ℝ ≃ₜ ℝ := (OrderIso.addRight (1:ℝ)).toHomeomorph

def expand : ℝ ≃ₜ ℝ := by
  have hm : StrictMono X := by
    intro x y h
    unfold X
    split_ifs <;> linarith
  exact (hm.orderIsoOfSurjective X (fun t => ⟨Y t,X_Y t⟩)).toHomeomorph

theorem action_shift : action x₀ = shift := Homeomorph.ext act_x₀
theorem action_expand : action x₁ = expand := Homeomorph.ext act_x₁

/-- Concrete subgroup generated directly by the two real-line formulas. -/
def lineF := Subgroup.closure ({shift,expand} : Set (ℝ ≃ₜ ℝ))

theorem realGroup_eq : realGroup = lineF := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    change action g ∈ lineF
    induction g using FReal.induction with
    | a => rw [action_shift]; exact Subgroup.subset_closure (by simp)
    | b => rw [action_expand]; exact Subgroup.subset_closure (by simp)
    | e => rw [map_one]; exact lineF.one_mem
    | mul g h u v => rw [map_mul]; exact lineF.mul_mem u v
    | inv g u => rw [map_inv]; exact lineF.inv_mem u
  · rw [lineF, Subgroup.closure_le]
    intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl
    · exact ⟨x₀,action_shift⟩
    · exact ⟨x₁,action_expand⟩

def lineEquiv : F ≃* ↥lineF := realEquiv.trans (MulEquiv.subgroupCongr realGroup_eq)
theorem lineEquiv_apply (g : F) (x : ℝ) : (lineEquiv g).val x = act g x := rfl

theorem slope_eps (g : F) (x : ℝ) : ∃ ε > (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) ε,
    act g (x+t) = act g x + (2:ℝ)^(exponent g x)*t := by
  obtain ⟨b,hb,k⟩ := slope_spec g x
  refine ⟨b-x,sub_pos.mpr hb,?_⟩
  rintro t ⟨p,q⟩
  rw [k (x+t) ⟨by linarith,by linarith⟩,add_sub_cancel_left]

theorem affine_piece (g : F) {a b : ℝ} (h : a < b)
    (k : Disjoint (Set.Ioo a b) (breaks g)) :
    ∀ y ∈ Set.Icc a b, act g y = act g a + (2:ℝ)^(exponent g a)*(y-a) := by
  have af := affine_of_regular (g := g) h (fun x hx =>
    Classical.byContradiction (fun p => Set.disjoint_left.mp k hx p))
  obtain ⟨c,hc,p⟩ := slope_spec g a
  let f := fun y => act g a + (2:ℝ)^(exponent g a)*(y-a)
  have t : AffOn f Set.univ := by
    refine ⟨(2:ℝ)^(exponent g a),act g a - (2:ℝ)^(exponent g a)*a,by positivity,?_⟩
    intro y _
    unfold f
    ring
  intro y hy
  have m := lt_min h hc
  exact af.unique t (Set.left_mem_Icc.mpr h.le) ⟨m.le,min_le_left _ _⟩ trivial trivial m
    (p a (Set.left_mem_Icc.mpr hc.le)) (p _ ⟨m.le,min_le_right _ _⟩) hy trivial

theorem depth_x₀ (x : ℝ) (h : Dyadic x) : depth (act x₀ x) = depth x := by
  simpa using h.depth_translate 1
theorem depth_x₀_inv (x : ℝ) (h : Dyadic x) : depth (act x₀⁻¹ x) = depth x := by
  simpa [sub_eq_add_neg] using h.depth_translate (-1)

theorem dyadic_bounded (a b : ℝ) (n : ℕ) :
    Set.Finite {x ∈ Set.Icc a b | Dyadic x ∧ depth x ≤ n} :=
  (finite_grid n a b).subset fun _ h => ⟨h.1,h.2.1.depth_le.mp h.2.2⟩

theorem affine_self {g : F} {a b : ℝ} (h : a < b)
    (aff : AffOn (act g) (Set.Icc a b))
    (onto : act g '' Set.Icc a b = Set.Icc a b) :
    Set.EqOn (act g) id (Set.Icc a b) := by
  have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr h.le
  have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr h.le
  have maps : Set.MapsTo (act g) (Set.Icc a b) (Set.Icc a b) :=
    fun x hx => onto ▸ (Set.mem_image_of_mem (act g) hx)
  obtain ⟨x,hx,xa⟩ := (show a ∈ act g '' Set.Icc a b by rw [onto]; exact ha)
  obtain ⟨y,hy,yb⟩ := (show b ∈ act g '' Set.Icc a b by rw [onto]; exact hb)
  exact fun _ hz => aff.fixed h
    (le_antisymm (((act g).monotone hx.1).trans_eq xa) (maps ha).1)
    (le_antisymm (maps hb).2 (yb.symm.trans_le ((act g).monotone hy.2))) hz

theorem infinite_order {g : F} (h : g ≠ 1) : orderOf g = 0 := by
  by_contra k
  exact pow_ne_one h (Nat.pos_of_ne_zero k) (pow_orderOf_eq_one g)

end FReal
