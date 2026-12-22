import Avoidance
import CompactPaths

/-! Abstract form of Proposition 2.1.
The only geometric inputs are avoidance, reversal stability of the test,
and finiteness and inversion symmetry of the balls. -/
namespace Automaticity
open Set Filter
variable {A G Q : Type} [Group G] [Fintype Q] [TopologicalSpace A] [DiscreteTopology A]
namespace Data
variable (d : Data A G Q) (a : A)

noncomputable def omegaSet (a : A) := limits (d.base a) d.good

noncomputable def point (x : Family G A) (f : G) (i : ℕ) :=
  val d.v (rayPrefix (x f) i)

omit [Fintype Q] [DiscreteTopology A] in
theorem nonempty [Finite A] : (d.omegaSet a).Nonempty := by
  apply limits_nonempty
  · exact fun _ _ _ nm h => safe_mono nm h
  · intro E n
    obtain ⟨g,hg⟩ := d.avoid E n
    exact ⟨g, fun f hf => hg f hf _ (d.accepted _) (d.represents _)⟩

omit [Fintype Q] [DiscreteTopology A] in
theorem closed : IsClosed (d.omegaSet a) := limits_closed _ _

omit [Fintype Q] [DiscreteTopology A] in
theorem invariant {x : Family G A} (hx : x ∈ d.omegaSet a) (h : G) :
    shift h x ∈ d.omegaSet a := limits_shift _ _ hx h

omit [Fintype Q] in
theorem copy {x : Family G A} (hx : x ∈ d.omegaSet a) (f h : G) (n : ℕ) :
    ∃ g, d.good (g*f) n ∧ d.good (g*h) n ∧
      (∀ i ≤ n, rayPrefix (x f) i = (invWord d.inv (d.nf (g*f))).take i) ∧
      (∀ i ≤ n, rayPrefix (x h) i = (invWord d.inv (d.nf (g*h))).take i) := by
  obtain ⟨g,hf,hh,ef,eh⟩ := limits_copy (d.base a) d.good hx f h n
  exact ⟨g,hf,hh,fun i hi => (rayPrefix_eq ef hi).symm.trans (d.base_prefix a hf hi),
    fun i hi => (rayPrefix_eq eh hi).symm.trans (d.base_prefix a hh hi)⟩

omit [Fintype Q] in
theorem all_segments {x : Family G A} (hx : x ∈ d.omegaSet a) (f : G) (i j : ℕ) :
    d.test ((rayPrefix (x f) j).drop i) := by
  obtain ⟨g,hg,_,e,_⟩ := d.copy a hx f f j
  rw [e j le_rfl]
  exact safe_reverse d.inv d.reverseTest (d.accepted _) hg i

theorem escape {x : Family G A} (hx : x ∈ d.omegaSet a) (f : G)
    {S : Set G} (hs : S.Finite) : ∀ᶠ i in atTop, d.point x f i ∉ S := by
  obtain ⟨D,hd⟩ := reverse_departure d.v d.inv d.inverse d.M d.normal hs
  filter_upwards [eventually_gt_atTop D] with i hi
  intro h
  obtain ⟨g,hg,_,e,_⟩ := d.copy a hx f f i
  unfold point at h
  rw [e i le_rfl] at h
  exact (not_le_of_gt hi) (hd _ (d.accepted _) i hg.1.le h)

/-- For a fixed prefix the partner belongs to a finite translate of a ball.
Departure bounds its index before approximating either ray. -/
theorem match_forward {x : Family G A} (hx : x ∈ d.omegaSet a) (f h : G) (i : ℕ) :
    ∃ j, d.ball ((d.point x f i)⁻¹ * h * d.point x (f*h) j) (d.K h) := by
  let p := d.point x f i
  let S := (fun b => h⁻¹ * p * b) '' {b | d.ball b (d.K h)}
  have hs : S.Finite := (d.finiteBall _).image _
  obtain ⟨D,hd⟩ := reverse_departure d.v d.inv d.inverse d.M d.normal hs
  obtain ⟨g,hg,_,e,t⟩ := d.copy a hx f (f*h) (max i D)
  have ht := d.comparison _ (d.accepted (g*f)) _ (d.accepted (g*(f*h)))
  have diff : (val d.v (d.nf (g*f)))⁻¹ * val d.v (d.nf (g*(f*h))) = h := by
    rw [represents, represents, ← mul_assoc g f h, inv_mul_cancel_left]
  rw [diff] at ht
  obtain ⟨j,hj,b⟩ := reverse_tracks d.v d.inv d.inverse ht
    ((le_max_left i D).trans hg.1.le)
  have ep : vertex d.v (invWord d.inv (d.nf (g*f))) i = p :=
    congrArg (val d.v) (e i (le_max_left _ _)).symm
  rw [diff, ep] at b
  have bound := hd _ (d.accepted _) j hj ⟨_, b, by dsimp; group⟩
  refine ⟨j, ?_⟩
  unfold point
  rw [t j (bound.trans (le_max_right _ _))]
  exact b

theorem match_backward {x : Family G A} (hx : x ∈ d.omegaSet a) (f h : G) (j : ℕ) :
    ∃ i, d.ball ((d.point x f i)⁻¹ * h * d.point x (f*h) j) (d.K h⁻¹) := by
  obtain ⟨i,b⟩ := d.match_forward a hx (f*h) h⁻¹ j
  refine ⟨i, ?_⟩
  simpa only [mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, mul_assoc] using d.symm _ _ b

end Data
end Automaticity

