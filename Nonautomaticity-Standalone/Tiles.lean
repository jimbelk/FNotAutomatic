import LineWords

/-! The tile invariant. The marked point and the image cell keep a
constant positive difference of depths throughout the segment. -/
noncomputable section
namespace Automaticity.Line
open FReal Set

def unitCell (m : ℤ) : Cell := ⟨m,0⟩
abbrev U := unitCell 0
@[simp] theorem unit_left (m : ℤ) : (unitCell m).left = m := by
  simp [unitCell,Cell.left]
@[simp] theorem unit_right (m : ℤ) : (unitCell m).right = m+1 := by
  simp [unitCell,Cell.right]
@[simp] theorem unit_inside (m : ℤ) : (unitCell m).inside = Ioo (m:ℝ) (m+1) := by
  simp [Cell.inside]
@[simp] theorem unit_closed (m : ℤ) : (unitCell m).closed = Icc (m:ℝ) (m+1) := by
  simp [Cell.closed]

structure Carries (g : G) (I J : Cell) : Prop where
  affine : AffOn (run g) I.closed
  left : run g I.left = J.left
  right : run g I.right = J.right

namespace Carries
variable {g h : G} {I J K : Cell}

theorem one (I : Cell) : Carries 1 I I :=
  ⟨⟨1,0,one_pos,by simp⟩,run_one _,run_one _⟩

theorem maps (p : Carries g I J) : MapsTo (run g) I.closed J.closed := by
  intro x hx
  exact ⟨p.left.symm.trans_le ((run g).monotone hx.1),
    ((run g).monotone hx.2).trans_eq p.right⟩

theorem interior (p : Carries g I J) : MapsTo (run g) I.inside J.inside := by
  intro x hx
  exact ⟨p.left.symm.trans_lt ((run g).strictMono hx.1),
    ((run g).strictMono hx.2).trans_eq p.right⟩

theorem formula (p : Carries g I J) {x : ℝ} (hx : x ∈ I.closed) :
    run g x = I.scale J x := I.eq_scale J p.affine p.left p.right hx

theorem fixed (p : Carries g I I) {x : ℝ} (hx : x ∈ I.closed) :
    run g x = x := (p.formula hx).trans (I.scale_self x)

theorem mul (p : Carries g I J) (q : Carries h J K) : Carries (g*h) I K := by
  constructor
  · obtain ⟨c,d,hc,e⟩ := q.affine.comp p.affine p.maps
    exact ⟨c,d,hc,fun x hx => (run_mul g h x).trans (e x hx)⟩
  · rw [run_mul,p.left,q.left]
  · rw [run_mul,p.right,q.right]

theorem inv (p : Carries g I J) : Carries g⁻¹ J I := by
  have l : run g⁻¹ J.left = I.left := by rw [← p.left,run_cancel]
  have r : run g⁻¹ J.right = I.right := by rw [← p.right,run_cancel]
  refine ⟨p.affine.inv ?_ (fun x _ => run_cancel' _ _),l,r⟩
  exact fun _ hx => ⟨l.symm.trans_le ((run g⁻¹).monotone hx.1),
    ((run g⁻¹).monotone hx.2).trans_eq r⟩

end Carries

theorem tile_step (s : S) (I : Cell) {t : ℝ} (ht : Dyadic t)
    (it : t ∈ I.inside) {d : ℕ} (hd : 0 < d) (eq : depth t = d + I.n)
    (lower : d ≤ depth (act s.val t)) :
    ∃ J, Carries (letter s) I J ∧ depth (act s.val t) = d + J.n := by
  obtain ⟨m,sub⟩ := I.integer_container
  have l := sub (left_mem_Icc.mpr I.lt.le)
  have r := sub (right_mem_Icc.mpr I.lt.le)
  have x := sub (Ioo_subset_Icc_self it)
  have aff : AffOn (run (letter s)) I.closed := (s.property.affine m).restrict sub
  rcases s.property.on_unit m with ⟨z,e⟩|e|e
  · refine ⟨I.translate z,⟨aff,(e _ l).trans (I.translate_ends z).1.symm,
      (e _ r).trans (I.translate_ends z).2.symm⟩,?_⟩
    rw [e t x, ht.depth_translate]
    exact eq
  · rw [e t x, ht.depth_double] at lower
    have hn : 0 < I.n := by omega
    refine ⟨I.double,⟨aff,(e _ l).trans (I.double_ends hn).1.symm,
      (e _ r).trans (I.double_ends hn).2.symm⟩,?_⟩
    rw [e t x,ht.depth_double]
    change depth t - 1 = d + (I.n - 1)
    omega
  · refine ⟨I.half,⟨aff,(e _ l).trans I.half_ends.1.symm,
      (e _ r).trans I.half_ends.2.symm⟩,?_⟩
    rw [e t x,ht.depth_half (by omega)]
    change depth t + 1 = d + (I.n + 1)
    omega

/-- Section 1, starting at an arbitrary cut of the word. -/
theorem trajectory (w : Word) {x : ℝ} (hx : Dyadic x) {i j : ℕ}
    (ij : i ≤ j) (jw : j ≤ w.length) (m : ℤ) (start : pos w x i ∈ (unitCell m).inside)
    (floorBound : ∀ k, i ≤ k → k ≤ j → depth (pos w x i) ≤ depth (pos w x k)) :
    ∃ J, Carries (ev (segment w i j)) (unitCell m) J ∧
      depth (pos w x j) = depth (pos w x i) + J.n := by
  induction j, ij using Nat.le_induction with
  | base =>
    rw [seg_self]
    exact ⟨_,Carries.one _,rfl⟩
  | succ j ij ih =>
    obtain ⟨I,p,e⟩ := ih (by omega) (fun k h k' => floorBound k h (by omega))
    have inside := p.interior start
    rw [pos_segment w x ij] at inside
    have posD : 0 < depth (pos w x i) :=
      (unitCell m).lt_depth start (pos_dyadic w hx i)
    have last := floorBound (j+1) (by omega) le_rfl
    rw [pos_step w x jw] at last
    obtain ⟨J,q,t⟩ := tile_step w[j] I (pos_dyadic w hx j) inside posD e last
    rw [seg_step w ij jw,pos_step w x jw]
    exact ⟨J,p.mul q,t⟩

theorem interval_lemma (w : Word) {x : ℝ} (hx : Dyadic x) (m : ℤ)
    (start : x ∈ Ioo (m:ℝ) (m+1))
    (floorBound : ∀ i ≤ w.length, depth x ≤ depth (pos w x i))
    (j : ℕ) (hj : j ≤ w.length) :
    ∃ J, Carries (vertex letter w j) (unitCell m) J ∧
      depth (pos w x j) = depth x + J.n := by
  have e := trajectory w hx (Nat.zero_le j) hj m (by simpa using start)
    (fun k _ le => by simpa using floorBound k (le.trans hj))
  simpa [segment,vertex,ev] using e

end Automaticity.Line
