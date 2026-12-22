import PathSpace
import WordBalls
import Pumping

/-! Abstract Proposition 2.1, with exactly the given radius K h in both directions. -/
namespace Automaticity
open Set Filter

variable {A G Q : Type} [Group G]

def raySet (v : A → G) (x : ℕ → A) : Set G :=
  Set.range fun i => val v (rayPrefix x i)

def PathProperties (v : A → G) (P : List A → Prop) (K : G → ℕ)
    (x : Family G A) : Prop :=
  (∀ S : Set G, S.Finite → ∀ᶠ i in atTop, val v (rayPrefix (x 1) i) ∉ S) ∧
  (∀ i j, P ((rayPrefix (x 1) j).drop i)) ∧
  ∀ h : G, hausdorffLE v (raySet v (x 1)) ((h * ·) '' raySet v ((shift h x) 1)) (K h)

theorem invariant_path_space [Fintype Q] [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A]
    (v : A → G) (ι : A → A) (hi : ∀ a, v (ι a) = (v a)⁻¹)
    (M : DFA A Q) (hn : Normal v M.accepts)
    (P : List A → Prop) (rev : ∀ u, P u → P (invWord ι u))
    (avoid : ∀ (E : Finset G) n, ∃ g, ∀ f ∈ E, ∀ w ∈ M.accepts,
      val v w = g*f → Safe M P w n)
    (K : G → ℕ)
    (comp : ∀ u ∈ M.accepts, ∀ w ∈ M.accepts,
      hausdorffLE v (prefixSet v u) (prefixSet v w) (K ((val v u)⁻¹ * val v w))) :
    ∃ Ω : Set (Family G A), Ω.Nonempty ∧ IsClosed Ω ∧ IsCompact Ω ∧
      (∀ x ∈ Ω, ∀ h, shift h x ∈ Ω) ∧ ∀ x ∈ Ω, PathProperties v P K x := by
  classical
  let a := Classical.choice (inferInstance : Nonempty A)
  let d : Data A G Q := ⟨v,ι,hi,M,hn,P,rev,avoid,wordBall v,wordBall_finite v,
    wordBall_symm v ι hi,K,fun u hu w hw => (tracks_iff v u w _).mpr (comp u hu w hw).1⟩
  have backward : Comparison v M.accepts (wordBall v) (fun g => K g⁻¹) := by
    intro u hu w hw
    simp only [mul_inv_rev, inv_inv]
    exact (tracks_iff v u w _).mpr (comp w hw u hu).2
  let e : Data A G Q := {d with K := fun g => K g⁻¹, comparison := backward}
  refine ⟨d.omegaSet a, d.nonempty a, d.closed a, (d.closed a).isCompact,
    fun _ hx h => d.invariant a hx h, ?_⟩
  intro x hx
  refine ⟨fun _ hs => d.escape a hx 1 hs, d.all_segments a hx 1, ?_⟩
  intro h
  have eq : shift h x 1 = x h := by simp [shift]
  rw [eq]
  constructor
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,b⟩ := d.match_forward a hx 1 h i
    rw [one_mul, mul_assoc] at b
    exact ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,b⟩
  · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    obtain ⟨i,b⟩ := e.match_backward a hx 1 h j
    rw [one_mul] at b
    change wordBall v _ (K (h⁻¹)⁻¹) at b
    rw [inv_inv] at b
    refine ⟨_,⟨i,rfl⟩,?_⟩
    have z := wordBall_symm v ι hi _ _ b
    simp only [mul_inv_rev, inv_inv, mul_assoc] at z ⊢
    exact z

end Automaticity
