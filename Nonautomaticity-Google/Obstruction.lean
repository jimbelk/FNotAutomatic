import SimultaneousRecurrence
import FinitePrefixRange

/-! Theorem 2 of the frozen manuscript (p123-obstruction).
The normal forms are unique. The bound is an arbitrary function of
the relative group element, used in both directions for each pair. -/
noncomputable section
namespace Automaticity.Line
open Set Filter

/-- A5 gives a ray whose prefix products leave every finite set. A8
makes their own range a finite set, which they can never leave. -/
theorem obstruction (L : Language S) (hn : RegularNormal letter L) :
    ¬ ∃ K : G → ℕ, Compared L K := by
  rintro ⟨K,hK⟩
  obtain ⟨N,w,escapes,bounds,finiteTrajectories⟩ := regular_recurrent_ray hn hK
  have finiteRange := finite_prefix_range bounds finiteTrajectories
  obtain ⟨i,hi⟩ := (escapes _ finiteRange).exists
  exact hi (mem_range_self i)

/-- The same theorem with regularity, uniqueness and the Hausdorff
bound on prefixes written out separately. -/
theorem no_prefix_hausdorff_bound (L : Language S) (reg : L.IsRegular)
    (normal : ∀ g : G, ∃! w : List S, w ∈ L ∧ ev w = g) :
    ¬ ∃ K : G → ℕ, ∀ u ∈ L, ∀ v ∈ L,
      hausdorffLE letter (prefixSet letter u) (prefixSet letter v) (K ((ev u)⁻¹ * ev v)) :=
  obstruction L ⟨reg,normal⟩

/-- The empty prefix occurs in both paths. Returning from a prefix of u
to that vertex takes at most u.length edges. -/
theorem directedBound_empty_prefix (u v : Word) {k : ℕ} (h : u.length ≤ k) :
    directedBound letter (prefixSet letter u) (prefixSet letter v) k := by
  apply (tracks_iff letter u v k).mp
  intro i hi
  refine ⟨0,Nat.zero_le _,?_⟩
  rw [show vertex letter v 0 = 1 by simp [vertex],mul_one]
  apply wordBall_symm letter flipLetter flip_value
  exact ⟨u.take i,by simp only [List.length_take]; exact (min_le_left _ _).trans (hi.trans h),rfl⟩

theorem prefix_bound_exists (u v : Word) :
    ∃ k, hausdorffLE letter (prefixSet letter u) (prefixSet letter v) k :=
  ⟨max u.length v.length,directedBound_empty_prefix u v (le_max_left _ _),
    directedBound_empty_prefix v u (le_max_right _ _)⟩

open Classical in
/-- Least common radius of the two directed vertex-set bounds in the
right Cayley graph. Prefix sets include index zero and the full word. -/
def prefixHausdorff (u v : Word) : ℕ := Nat.find (prefix_bound_exists u v)

theorem prefixHausdorff_le_iff (u v : Word) (k : ℕ) :
    prefixHausdorff u v ≤ k ↔
      hausdorffLE letter (prefixSet letter u) (prefixSet letter v) k := by
  classical
  unfold prefixHausdorff
  refine ⟨fun le => ?_, Nat.find_min' (prefix_bound_exists u v)⟩
  have b := Nat.find_spec (prefix_bound_exists u v)
  have mono {U V : Set G} (d : directedBound letter U V (Nat.find (prefix_bound_exists u v))) :
      directedBound letter U V k := by
    intro g hg
    obtain ⟨f,hf,h⟩ := d g hg
    exact ⟨f,hf,wordBall_mono letter h le⟩
  exact ⟨mono b.1,mono b.2⟩

/-- Theorem 2 with the numerical Hausdorff distance on prefix vertices. -/
theorem theorem_two (L : Language S) (reg : L.IsRegular)
    (normal : ∀ g : G, ∃! w : List S, w ∈ L ∧ ev w = g) :
    ¬ ∃ K : G → ℕ, ∀ u ∈ L, ∀ v ∈ L, prefixHausdorff u v ≤ K ((ev u)⁻¹ * ev v) := by
  rintro ⟨K,h⟩
  exact obstruction L ⟨reg,normal⟩
    ⟨K,fun u hu v hv => (prefixHausdorff_le_iff u v _).mp (h u hu v hv)⟩

end Automaticity.Line
