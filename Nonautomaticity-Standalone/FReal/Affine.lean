import FReal.Cells

noncomputable section
namespace FReal

/-- Agreement with an orientation-preserving affine map on a set. -/
def AffOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ ∀ x ∈ s, f x = c*x+d

variable {s t : Set ℝ} {f g : ℝ → ℝ} {a b : ℝ}
theorem AffOn.restrict (h : AffOn f s) (k : t ⊆ s) : AffOn f t := by
  obtain ⟨c,d,p,q⟩ := h
  exact ⟨c,d,p,fun x hx => q x (k hx)⟩

theorem AffOn.comp (h : AffOn f s) (k : AffOn g t) (m : Set.MapsTo g t s) :
    AffOn (fun x => f (g x)) t := by
  obtain ⟨c,d,p,q⟩ := h
  obtain ⟨u,v,r,w⟩ := k
  refine ⟨c*u,c*v+d,mul_pos p r,fun x hx => ?_⟩
  dsimp only
  rw [q _ (m hx), w _ hx]
  ring

theorem AffOn.inv (h : AffOn f s) (m : Set.MapsTo g t s) (k : ∀ x ∈ t, f (g x) = x) :
    AffOn g t := by
  obtain ⟨c,d,p,q⟩ := h
  refine ⟨c⁻¹,-d/c,inv_pos.mpr p,fun x hx => ?_⟩
  have e := q _ (m hx)
  rw [k x hx] at e
  field_simp
  linarith

theorem AffOn.unique (h : AffOn f s) (k : AffOn g t) (ha : a ∈ s) (hb : b ∈ s)
    (ha' : a ∈ t) (hb' : b ∈ t) (lt : a < b) (ea : f a = g a) (eb : f b = g b)
    {x : ℝ} (hs : x ∈ s) (ht : x ∈ t) : f x = g x := by
  obtain ⟨c,d,p,q⟩ := h
  obtain ⟨u,v,r,w⟩ := k
  rw [q _ ha,w _ ha'] at ea
  rw [q _ hb,w _ hb'] at eb
  have eq : c = u := mul_right_cancel₀ (sub_ne_zero.mpr lt.ne') (by linarith)
  subst u
  rw [q _ hs,w _ ht]
  linarith

theorem AffOn.fixed (h : AffOn f (Set.Icc a b)) (lt : a < b) (ea : f a = a)
    (eb : f b = b) {x : ℝ} (hx : x ∈ Set.Icc a b) : f x = x :=
  h.unique (g := id) (t := Set.univ) ⟨1,0,one_pos,by simp⟩
    (Set.left_mem_Icc.mpr lt.le) (Set.right_mem_Icc.mpr lt.le)
    trivial trivial lt ea eb hx trivial

namespace Cell
variable (I J K : Cell)
def scale (x : ℝ) := J.left + J.len / I.len * (x-I.left)
theorem scale_left : I.scale J I.left = J.left := by simp [scale]
theorem scale_right : I.scale J I.right = J.right := by
  rw [scale, I.length_eq, div_mul_cancel₀ _ I.positive.ne', ← J.length_eq]
  ring
theorem scale_affine (s : Set ℝ) : AffOn (I.scale J) s := by
  refine ⟨J.len/I.len,J.left-J.len/I.len*I.left,div_pos J.positive I.positive,fun x _ => ?_⟩
  unfold scale
  ring
theorem scale_mono : StrictMono (I.scale J) := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (div_pos J.positive I.positive)) _
theorem scale_maps : Set.MapsTo (I.scale J) I.closed J.closed := by
  intro x hx
  exact ⟨(I.scale_left J).symm.trans_le ((I.scale_mono J).monotone hx.1),
    ((I.scale_mono J).monotone hx.2).trans_eq (I.scale_right J)⟩
theorem scale_comp (x : ℝ) : J.scale K (I.scale J x) = I.scale K x := by
  have hi := I.positive
  have hj := J.positive
  unfold scale
  field_simp
  ring
@[simp] theorem scale_self (x : ℝ) : I.scale I x = x := by
  rw [scale, div_self I.positive.ne']
  ring
@[simp] theorem scale_inv (x : ℝ) : J.scale I (I.scale J x) = x := by
  rw [scale_comp, scale_self]
theorem eq_scale (h : AffOn f I.closed) (a : f I.left = J.left) (b : f I.right = J.right)
    {x : ℝ} (hx : x ∈ I.closed) : f x = I.scale J x :=
  h.unique (I.scale_affine J I.closed) (Set.left_mem_Icc.mpr I.lt.le)
    (Set.right_mem_Icc.mpr I.lt.le) (Set.left_mem_Icc.mpr I.lt.le)
    (Set.right_mem_Icc.mpr I.lt.le) I.lt (a.trans (I.scale_left J).symm)
    (b.trans (I.scale_right J).symm) hx hx
end Cell
end FReal
