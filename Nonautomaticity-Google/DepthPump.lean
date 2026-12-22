import PumpGeometry

noncomputable section
namespace Automaticity.Line
open FReal Set

theorem rise {s : F} (hs : Letter s) {t : ℝ} (ht : Dyadic t)
    (h : depth t < depth (act s t)) : act s t ∈ U.inside := by
  rcases hs with rfl|rfl|rfl|rfl
  · rw [depth_x₀ t ht] at h; omega
  · rw [depth_x₀_inv t ht] at h; omega
  · rw [depth_x₁ ht] at h; split_ifs at h <;> omega
  · rw [depth_x₁_inv ht] at h
    split_ifs at h with p
    · simp only [U,unit_inside,Int.cast_zero,zero_add,act_x₁_inv,Y,
        ite_eq_right (not_le.mpr p.1),ite_eq_left p.2.le,mem_Ioo]
      constructor <;> linarith [p.1,p.2]
    · omega

theorem fall {s : F} (hs : Letter s) {t : ℝ} (ht : Dyadic t)
    (h : depth (act s t) < depth t) : t ∈ U.inside := by
  have e := rise hs.inv (ht.act_mem s) (by simpa using h)
  simpa using e

def heights (w : Word) (x : ℝ) (i : ℕ) : ℤ := depth (pos w x i)

variable {w : Word} {x : ℝ} {c i j r k : ℕ} {l h : ℤ}

theorem depth_ends (hx : Dyadic x)
    (o : Component (heights w x) w.length c l i k) :
    pos w x i ∈ U.inside ∧ pos w x k ∈ U.inside := by
  have e := o.prev.trans_eq o.entry.symm
  have f := o.next.trans_eq o.exitHeight.symm
  unfold heights at e f
  have il := o.left
  have ik := o.before.trans o.after
  have kw := o.right
  have prev : i-1 < w.length := by omega
  have t : pos w x i = act w[i-1].val (pos w x (i-1)) := by
    simpa only [Nat.sub_add_cancel il] using pos_step w x prev
  rw [t] at e ⊢
  rw [pos_step w x kw] at f
  exact ⟨rise w[i-1].property (pos_dyadic w hx _) (by exact_mod_cast e),
    fall w[k].property (pos_dyadic w hx _) (by exact_mod_cast f)⟩

theorem depth_part (hx : Dyadic x)
    (o : Component (heights w x) w.length c l i k)
    (ij : i ≤ j) (jk : j ≤ k) (tj : pos w x j ∈ U.inside) :
    ∃ J, Carries (ev (segment w i j)) U J ∧
      heights w x j = l + J.n ∧ J.closed ⊆ U.closed := by
  obtain ⟨J,p,e⟩ := trajectory w hx ij (jk.trans o.right.le) 0 (depth_ends hx o).1
    (fun a ia aj => by
      have z := o.entry.trans_le (o.inside a ia (aj.trans jk))
      unfold heights at z
      exact_mod_cast z)
  have mem := p.interior (depth_ends hx o).1
  rw [pos_segment w x ij] at mem
  refine ⟨J,p,?_,J.nested U mem tj (Nat.zero_le _)⟩
  rw [← o.entry]
  unfold heights
  exact_mod_cast e

theorem depth_return (hx : Dyadic x)
    (o : Component (heights w x) w.length c l i k) :
    Carries (ev (segment w i k)) U U := by
  obtain ⟨J,p,e,sub⟩ := depth_part hx o (o.before.trans o.after) le_rfl (depth_ends hx o).2
  have z : J.n = 0 := by have := o.exitHeight; omega
  have a := sub (left_mem_Icc.mpr J.lt.le)
  have b := sub (right_mem_Icc.mpr J.lt.le)
  have je : J = U := by
    obtain ⟨m,n⟩ := J
    change n = 0 at z
    subst n
    have p₀ : (m:ℝ) ∈ Icc (0:ℝ) 1 := by simpa [U,Cell.left] using a
    have p₁ : (m:ℝ)+1 ∈ Icc (0:ℝ) 1 := by simpa [U,Cell.right] using b
    have mm : (m:ℝ) = 0 := by linarith [p₀.1,p₁.2]
    have mz : m = 0 := by exact_mod_cast mm
    subst m
    rfl
  rwa [je] at p

theorem depth_pump (hx : Dyadic x)
    (o : Component (heights w x) w.length c l i k)
    (t : Component (heights w x) w.length c h j r) (lh : l < h) :
    ∃ a, Pump U (ev (segment w i j)) (ev (segment w j r)) (ev (segment w r k)) a := by
  obtain ⟨ij,rk⟩ := o.nested t lh
  have jr := t.before.trans t.after
  obtain ⟨J,p,e,sub⟩ := depth_part hx o ij.le (jr.trans rk.le) (depth_ends hx t).1
  have posJ : 0 < J.n := by have := t.entry; omega
  refine ⟨J.n,compression p sub posJ (depth_return hx t) ?_⟩
  rw [seg_comp w ij.le jr,seg_comp w (ij.le.trans jr) rk.le]
  exact depth_return hx o

end Automaticity.Line

