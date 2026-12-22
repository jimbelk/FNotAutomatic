import LineAvoidance
import GridCounting
import Box

/-! The covering lemma and Proposition 2.1 for Thompson's group F. -/
noncomputable section
namespace Automaticity.Line
open FReal Set

theorem noncovering : Noncovering := by
  classical
  intro T finite thin
  let := finite.fintype
  choose l r lt uniq using fun i : T => thin i.val i.property
  obtain ⟨C,sub,sep⟩ := disjoint_cells l r lt
  let m := Fintype.card T + 1
  obtain ⟨B⟩ := box_exists C sep m
  by_contra! cover
  have colorable (x : T → Fin m) : ∃ i : T, B.atIndex x ∈ i.val := by
    obtain ⟨t,ht,h⟩ := cover (B.atIndex x)
    exact ⟨⟨t,ht⟩,h⟩
  choose color mem using colorable
  apply grid_count (Nat.lt_succ_self (Fintype.card T)) color
  intro x y i ex ey same
  have a := mem x
  have b := mem y
  rw [ex] at a
  rw [ey] at b
  have eq := uniq i _ a _ b (Set.Subset.trans (B.difference same) (sub i))
  exact congrFun (B.injective eq) i

theorem avoidance {Q : Type} [Fintype Q] (M : DFA S Q)
    {K : G → ℕ} (comp : Compared M.accepts K) (E : Finset G) (n : ℕ) :
    ∃ g, ∀ f ∈ E, ∀ w ∈ M.accepts, ev w = g*f →
      Safe M (Excursion (Fintype.card Q ^ 2)) w n :=
  line_avoidance M noncovering comp E n

/-- The concrete path-space conclusion. All comparisons are at the original
radius K(h). Each segment satisfies both bounds for every dyadic input. -/
theorem thompson_path_space {Q : Type} [Fintype Q] (M : DFA S Q)
    (hn : Normal letter M.accepts) {K : G → ℕ} (comp : Compared M.accepts K) :
    ∃ Ω : Set (Family G S), Ω.Nonempty ∧ IsClosed Ω ∧ IsCompact Ω ∧
      (∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω) ∧
      ∀ x ∈ Ω, PathProperties letter (Excursion (Fintype.card Q ^ 2)) K x :=
  path_space M noncovering hn comp

/-- Remove the choice of a finite automaton from the hypotheses.
The constant N in the two excursion bounds is uniform on the entire space. -/
theorem regular_path_space {L : Language S} (hn : RegularNormal letter L)
    {K : G → ℕ} (comp : Compared L K) :
    ∃ (N : ℕ) (Ω : Set (Family G S)), Ω.Nonempty ∧ IsClosed Ω ∧ IsCompact Ω ∧
      (∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω) ∧
      ∀ x ∈ Ω, PathProperties letter (Excursion N) K x := by
  obtain ⟨⟨Q,inst,M,rfl⟩,normal⟩ := hn
  exact ⟨_,thompson_path_space M normal comp⟩

end Automaticity.Line
