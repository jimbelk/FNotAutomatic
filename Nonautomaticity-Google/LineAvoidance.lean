import Comparison

/-! Deduce avoidance from the covering property for thin sets. -/
noncomputable section
namespace Automaticity.Line
open FReal Set

theorem Thin.singleton (g : G) : Thin {g} := by
  refine ⟨0,1,zero_lt_one,?_⟩
  intro f hf h hh _
  exact (mem_singleton_iff.mp hf).trans (mem_singleton_iff.mp hh).symm

theorem Thin.translate {T : Set G} (p : Thin T) (b : G) : Thin ((· * b) '' T) := by
  obtain ⟨l,r,lt,h⟩ := p
  refine ⟨run b l,run b r,(run b).strictMono lt,?_⟩
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ s
  apply congrArg (· * b)
  apply h f hf g hg
  have e := confined_conj b⁻¹ s
  have eq : (b⁻¹)⁻¹ * ((f*b)⁻¹ * (g*b)) * b⁻¹ = f⁻¹ * g := by group
  rw [eq] at e
  apply Set.Subset.trans e
  simp

def Noncovering : Prop :=
  ∀ (T : Set (Set G)), T.Finite → (∀ t ∈ T, Thin t) → ∃ g : G, ∀ t ∈ T, g ∉ t

variable {Q : Type} [Fintype Q] (M : DFA S Q)

theorem line_avoidance (nc : Noncovering) {K : G → ℕ} (comp : Compared M.accepts K)
    (E : Finset G) (n : ℕ) :
    ∃ g, ∀ f ∈ E, ∀ w ∈ M.accepts, ev w = g*f →
      Safe M (Excursion (Fintype.card Q ^ 2)) w n := by
  classical
  let B := {w : Word | w.length ≤ n}
  have fb : B.Finite := List.finite_length_le _ _
  let bad := {q | Exceptional M (Excursion (Fintype.card Q ^ 2)) q}
  let T := ({({1} : Set G)} : Set (Set G)) ∪ access M '' bad
  have ft : T.Finite := (finite_singleton _).union ((Set.toFinite bad).image _)
  have thinT : ∀ t ∈ T, Thin t := by
    rintro t (e|⟨q,hq,rfl⟩)
    · rw [mem_singleton_iff.mp e]
      exact Thin.singleton _
    · exact comparison M comp hq
  let Z : Set G := ⋃ f ∈ (E : Set G), (fun w => ev w * f⁻¹) '' B
  have fz : Z.Finite := E.finite_toSet.biUnion fun f _ => fb.image _
  let R : Set (Set G) := ⋃ z ∈ Z, (fun t => (· * z) '' t) '' T
  have fr : R.Finite := fz.biUnion fun z _ => ft.image _
  have thinR : ∀ t ∈ R, Thin t := by
    intro t ht
    obtain ⟨z,hz⟩ := mem_iUnion.mp ht
    obtain ⟨_,u,ht',rfl⟩ := mem_iUnion.mp hz
    exact (thinT _ ht').translate z
  obtain ⟨g,hg⟩ := nc R fr thinR
  refine ⟨g,?_⟩
  intro f hf w hw valw
  have avoid (u : Word) (hu : u.length ≤ n) (t : Set G) (ht : t ∈ T) :
      g ∉ (· * (ev u * f⁻¹)) '' t := by
    apply hg
    have z : ev u * f⁻¹ ∈ Z := mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,⟨u,hu,rfl⟩⟩⟩
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨z,⟨t,ht,rfl⟩⟩⟩
  constructor
  · by_contra! le
    apply avoid w le {1} (Or.inl rfl)
    exact ⟨1,rfl,by dsimp only; rw [one_mul,valw,mul_inv_cancel_right]⟩
  · intro a u eq le exc
    apply avoid u le (access M (M.eval a)) (Or.inr ⟨_,exc,rfl⟩)
    refine ⟨ev a,⟨a,rfl,rfl⟩,?_⟩
    dsimp only
    rw [← mul_assoc,show ev a * ev u = ev w by rw [eq]; exact (val_append _ _ _).symm,
      valw,mul_inv_cancel_right]

scoped instance : TopologicalSpace S := ⊥
scoped instance : DiscreteTopology S := ⟨rfl⟩

theorem path_space (nc : Noncovering)
    (hn : Normal letter M.accepts) {K : G → ℕ} (comp : Compared M.accepts K) :
    ∃ Ω : Set (Family G S), Ω.Nonempty ∧ IsClosed Ω ∧ IsCompact Ω ∧
      (∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω) ∧
      ∀ x ∈ Ω, PathProperties letter (Excursion (Fintype.card Q ^ 2)) K x :=
  invariant_path_space letter flipLetter flip_value M hn _ (reverse_excursion _)
    (line_avoidance M nc comp) K comp

end Automaticity.Line

