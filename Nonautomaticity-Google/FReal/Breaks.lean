import FReal.Generators
import FReal.Support

noncomputable section
namespace FReal
open Set
def Regular (g : F) (x : ℝ) :=
  ∃ a b : ℝ, a < x ∧ x < b ∧ AffOn (act g) (Icc a b)
def breaks (g : F) := {x : ℝ | ¬ Regular g x}

variable {g h : F} {x a b : ℝ}
theorem regular_of_affine (p : AffOn (act g) (Icc a b)) (k : x ∈ Ioo a b) :
    Regular g x := ⟨a,b,k.1,k.2,p⟩

theorem Regular.inv (p : Regular g x) : Regular g⁻¹ (act g x) := by
  obtain ⟨a,b,u,v,k⟩ := p
  refine ⟨act g a,act g b,(act g).strictMono u,(act g).strictMono v,
    k.inv ?_ (fun y _ => act_cancel g y)⟩
  rintro y ⟨l,r⟩
  exact ⟨(act g).le_iff_le.mp (by rw [act_cancel]; exact l),
    (act g).le_iff_le.mp (by rw [act_cancel]; exact r)⟩

theorem Regular.mul (p : Regular g (act h x)) (q : Regular h x) : Regular (g*h) x := by
  obtain ⟨a,b,u,v,k⟩ := p
  obtain ⟨c,d,s,t,j⟩ := q
  have ha : act h⁻¹ a < x := (act h).lt_iff_lt.mp (by rw [act_cancel]; exact u)
  have hb : x < act h⁻¹ b := (act h).lt_iff_lt.mp (by rw [act_cancel]; exact v)
  refine ⟨max c (act h⁻¹ a),min d (act h⁻¹ b),max_lt s ha,lt_min t hb,?_⟩
  have e : ⇑(act (g*h)) = fun y => act g (act h y) := funext (act_mul g h)
  rw [e]
  apply k.comp (j.restrict (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)))
  rintro y ⟨l,r⟩
  have f := (act h).monotone (max_le_iff.mp l).2
  have i := (act h).monotone (le_min_iff.mp r).2
  rw [act_cancel] at f i
  exact ⟨f,i⟩

theorem break_post (p : Regular g (act h x)) : x ∈ breaks (g*h) ↔ x ∈ breaks h := by
  apply not_congr
  refine ⟨fun r => ?_,p.mul⟩
  have k := p.inv
  rw [← act_mul] at k
  simpa only [inv_mul_cancel_left] using k.mul r

theorem break_pre (q : Regular h x) : x ∈ breaks (g*h) ↔ act h x ∈ breaks g := by
  apply not_congr
  refine ⟨fun r => ?_,fun r => r.mul q⟩
  have k : Regular (g*h) (act h⁻¹ (act h x)) := by rw [act_inv]; exact r
  simpa only [mul_inv_cancel_right] using k.mul q.inv

theorem breaks_mul (g h : F) :
    breaks (g*h) ⊆ breaks h ∪ act h⁻¹ '' breaks g := by
  intro x hx
  by_cases k : Regular h x
  · exact Or.inr ⟨act h x,(break_pre k).mp hx,act_inv h x⟩
  exact Or.inl k

private theorem reg0 (x : ℝ) : Regular x₀ x :=
  ⟨x-1,x+1,by linarith,by linarith,1,1,one_pos,by simp⟩

private theorem reg1 (hx : x ≠ 0) (hy : x ≠ 1) : Regular x₁ x := by
  rcases lt_or_gt_of_ne hx with u|u
  · refine ⟨x-1,0,by linarith,u,1,0,one_pos,?_⟩
    rintro y ⟨a,b⟩
    rw [act_x₁,X,ite_eq_left b]; ring
  rcases lt_or_gt_of_ne hy with v|v
  · exact ⟨0,1,u,v,2,0,by norm_num,by
      rintro y ⟨a,b⟩; rw [act_x₁,X]; split_ifs <;> linarith⟩
  exact ⟨1,x+1,v,by linarith,1,1,one_pos,by
    rintro y ⟨a,b⟩; rw [act_x₁,X]; split_ifs <;> linarith⟩

theorem break_data (g : F) : (breaks g).Finite ∧ ∀ x ∈ breaks g, Dyadic x := by
  induction g using FReal.induction with
  | a =>
    have e : breaks x₀ = ∅ := eq_empty_of_forall_notMem fun x h => h (reg0 x)
    simp [e]
  | b =>
    have h : breaks x₁ ⊆ ({0,1} : Set ℝ) := by
      intro y k
      by_contra m
      simp at m
      exact k (reg1 m.1 m.2)
    refine ⟨((finite_singleton (1:ℝ)).insert 0).subset h,fun y hy => ?_⟩
    have j := h hy
    simp at j
    rcases j with rfl|rfl
    · simpa using dyadic_int 0
    · simpa using dyadic_int 1
  | e =>
    have e : breaks 1 = ∅ := eq_empty_of_forall_notMem fun x h =>
      h ⟨x-1,x+1,by linarith,by linarith,1,0,one_pos,by simp⟩
    simp [e]
  | mul g h p q =>
    refine ⟨(q.1.union (p.1.image _)).subset (breaks_mul g h),fun x hx => ?_⟩
    rcases breaks_mul g h hx with k|⟨y,hy,rfl⟩
    · exact q.2 _ k
    exact (p.2 y hy).act_mem _
  | inv g p =>
    have h : breaks g⁻¹ ⊆ act g '' breaks g := by
      intro y k
      obtain ⟨z,rfl⟩ := (act g).surjective y
      exact ⟨z,fun u : Regular g z => k u.inv,rfl⟩
    refine ⟨(p.1.image _).subset h,fun x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := h hx
    exact (p.2 y hy).act_mem _


/-- On a connected interval, local affine formulas agree on overlaps. -/
theorem affine_of_regular (hab : a < b) (hr : ∀ x ∈ Ioo a b, Regular g x) :
    AffOn (act g) (Icc a b) := by
  obtain ⟨x,hx⟩ := exists_between hab
  obtain ⟨l,r,hl,ht,c,d,hc,e⟩ := hr x hx
  let E := {y | act g y = c*y+d}
  let U := interior E
  have hU : IsOpen U := isOpen_interior
  have hxU : x ∈ U := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Ioo_mem_nhds hl ht) fun y hy => e y (Ioo_subset_Icc_self hy))
  have cover : Ioo a b ⊆ U ∪ interior Uᶜ := by
    intro y hy
    obtain ⟨s,t,hs,ht,k⟩ := hr y hy
    by_cases p : (Ioo s t ∩ U).Nonempty
    · obtain ⟨z,hz,hzu⟩ := p
      obtain ⟨u,v,⟨hu,hv⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        ((isOpen_Ioo.inter hU).mem_nhds (show z ∈ Ioo s t ∩ U from ⟨hz,hzu⟩))
      obtain ⟨w,hzw,hwv⟩ := exists_between hv
      have hw := sub (show w ∈ Ioo u v from ⟨hu.trans hzw,hwv⟩)
      have j : Icc s t ⊆ E := by
        intro i hi
        exact k.unique (g := fun u => c*u+d) (t := univ) ⟨c,d,hc,fun _ _ => rfl⟩
          (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hw.1) trivial trivial hzw
          (interior_subset hzu) (interior_subset hw.2) hi trivial
      exact Or.inl (interior_maximal (Ioo_subset_Icc_self.trans j) isOpen_Ioo ⟨hs,ht⟩)
    exact Or.inr (interior_maximal (show Ioo s t ⊆ Uᶜ from
      fun z hz hzu => p ⟨z,hz,hzu⟩) isOpen_Ioo ⟨hs,ht⟩)
  have sub : Ioo a b ⊆ U := IsPreconnected.subset_left_of_subset_union hU isOpen_interior
    (disjoint_compl_right.mono_right interior_subset) cover ⟨x,hx,hxU⟩ isPreconnected_Ioo
  have cl : IsClosed E := isClosed_eq (act g).continuous
    ((continuous_const.mul continuous_id).add continuous_const)
  have z := closure_minimal (sub.trans (interior_subset : U ⊆ E)) cl
  rw [closure_Ioo hab.ne] at z
  exact ⟨c,d,hc,fun _ h => z h⟩

theorem interior_break (h : Supported g (Ioo a b)) (ne : g ≠ 1) :
    ∃ x ∈ Ioo a b, x ∈ breaks g := by
  obtain ⟨x,hx⟩ := moved ne
  have u : x ∈ Ioo a b := h hx
  by_contra! p
  have k := affine_of_regular (g := g) (u.1.trans u.2)
    (fun y hy => Classical.byContradiction (p y hy))
  exact hx (k.fixed (u.1.trans u.2) (h.fix (by simp)) (h.fix (by simp)) (Ioo_subset_Icc_self u))

end FReal
