import TwoTapes
import BlockCuts

/-! A group-valued multiplier has bounded prefix differences on any
finite accepting machine. Complete both prefixes by a fixed continuation
from their current state. This argument needs no bound on tape delay. -/
namespace Automaticity.Async
variable {A B G Q : Type} [Group G] {v : A → G} {L : Language A} {g : G}

theorem lift_cut (f : B → List A) (hf : ∀ b, (f b).length ≤ 1) (z : List B) (i : ℕ) :
    ∃ p s, z = p ++ s ∧ (z.flatMap f).take i = p.flatMap f := by
  induction z generalizing i with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons b z ih =>
    cases i with
    | zero => exact ⟨[],b::z,rfl,rfl⟩
    | succ i =>
      obtain ⟨p,s,rfl,e⟩ := ih (i + 1 - (f b).length)
      refine ⟨b::p,s,rfl,?_⟩
      rw [List.flatMap_cons,List.take_append,List.take_of_length_le
        ((hf b).trans (Nat.succ_pos i)),e,List.flatMap_cons]

theorem tape_bound (f h : B → List A) (hf : ∀ b, (f b).length ≤ 1)
    (z : List B) (k : ℕ)
    (bound : ∀ p s, z = p ++ s →
      wordBall v ((val v (p.flatMap f))⁻¹ * val v (p.flatMap h)) k) :
    directedBound v (prefixSet v (z.flatMap f)) (prefixSet v (z.flatMap h)) k := by
  rintro _ ⟨i,_,rfl⟩
  obtain ⟨p,s,rfl,e⟩ := lift_cut f hf z i
  rw [List.flatMap_append (f := h),vertex,e]
  exact ⟨_,prefix_boundary v _ _,bound _ _ rfl⟩

theorem finite_ball (surj : Function.Surjective (val v)) {D : Set G} (hf : D.Finite) :
    ∃ k, ∀ x ∈ D, wordBall v x k := by
  choose spell hs using surj
  obtain ⟨k,hk⟩ := (hf.image (fun g => (spell g).length)).exists_le
  exact ⟨k,fun x hx => ⟨spell x,hk _ ⟨x,hx,rfl⟩,hs x⟩⟩

/-- At every live state the difference of the two prefix values is
fixed, since one accepting suffix works for all paths to this state. -/
theorem finite_differences [Fintype Q] (D : DFA (A ⊕ A) Q)
    (sound : ∀ z ∈ D.accepts, val v (tape₁ z) * g = val v (tape₂ z)) :
    ∃ E : Set G, E.Finite ∧ ∀ p s, p ++ s ∈ D.accepts →
      (val v (tape₁ p))⁻¹ * val v (tape₂ p) ∈ E := by
  let I := {q : Q // Live D q}
  let tail (i : I) := Classical.choose i.property
  let diff (i : I) := val v (tape₁ (tail i)) * g * (val v (tape₂ (tail i)))⁻¹
  refine ⟨Set.range diff,Set.finite_range _,?_⟩
  intro p s h
  rw [DFA.mem_accepts,DFA.eval,run_append] at h
  let i : I := ⟨D.eval p,s,h⟩
  have acc : p ++ tail i ∈ D.accepts := by
    rw [DFA.mem_accepts,DFA.eval,run_append]
    exact Classical.choose_spec i.property
  have eq := sound _ acc
  rw [tape₁_append,tape₂_append,val_append,val_append] at eq
  refine ⟨i,?_⟩
  unfold diff
  rw [eq_inv_mul_iff_mul_eq,← mul_assoc,← mul_assoc,eq,mul_inv_cancel_right]

def bounded (v : A → G) (L : Language A) (g : G) : Prop :=
  ∃ k : ℕ, ∀ u w, multRel v L g u w →
    hausdorffLE v (prefixSet v u) (prefixSet v w) k

theorem rational_bounded (surj : Function.Surjective (val v))
    (hr : Rational (multRel v L g)) : bounded v L g := by
  obtain ⟨_,⟨Q,inst,D,rfl⟩,spec⟩ := hr
  have sound (z) (hz : z ∈ D.accepts) :=
    ((spec (tape₁ z) (tape₂ z)).mpr ⟨z,hz,rfl,rfl⟩).2.2
  obtain ⟨E,hf,he⟩ := finite_differences D sound
  obtain ⟨k,hk⟩ := finite_ball surj (hf.union (hf.image Inv.inv))
  refine ⟨k,?_⟩
  intro u w hw
  obtain ⟨z,hz,rfl,rfl⟩ := (spec _ _).mp hw
  constructor
  · apply tape_bound fstOut sndOut (by intro b; cases b <;> simp [fstOut]) z
    rintro p s rfl
    exact hk _ (Or.inl (he p s hz))
  · apply tape_bound sndOut fstOut (by intro b; cases b <;> simp [sndOut]) z
    rintro p s rfl
    exact hk _ (Or.inr ⟨_,he p s hz,by rw [mul_inv_rev,inv_inv]; rfl⟩)


theorem bounded_mul (hc : covers v L) {x y : G}
    (hx : bounded v L x) (hy : bounded v L y) : bounded v L (x*y) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨k+n,?_⟩
  rintro u w ⟨hu,hw,e⟩
  obtain ⟨t,ht,et⟩ := hc (val v u * x)
  exact hausdorff_triangle v (hk u t ⟨hu,ht,et.symm⟩)
    (hn t w ⟨ht,hw,by rw [et,mul_assoc,e]⟩)

theorem all_bounded (hc : covers v L) {d : B → G}
    (gen : Function.Surjective (val d))
    (base : ∀ x ∈ generators d, bounded v L x) (x : G) : bounded v L x := by
  obtain ⟨w,rfl⟩ := gen x
  induction w with
  | nil => exact base 1 (Set.mem_insert _ _)
  | cons a w ih =>
    have h : val d (a :: w) = d a * val d w := by simp [val]
    rw [h]
    exact bounded_mul hc (base _ (Set.mem_insert_of_mem _ ⟨a,rfl⟩)) ih

end Automaticity.Async
