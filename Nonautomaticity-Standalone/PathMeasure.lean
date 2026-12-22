import FiniteTrajectories
import PaperLib.GroupTheory.Amenable.FixedPoint

/-! Section 3, construction of an invariant regular Borel probability.
Only local instances are used for the left action and the discrete group. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal MeasureTheory

variable {Ω : Set (Family G S)}

def shiftOn (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω) (h : G) (x : Ω) : Ω :=
  ⟨Automaticity.shift h x.val,inv x.val x.property h⟩

theorem continuous_shiftOn (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω) (h : G) :
    Continuous (shiftOn inv h) :=
  ((continuous_shift h).comp continuous_subtype_val).subtype_mk _

/-- Turn the right shift into a left action by passing to inverses. -/
@[instance_reducible] def fixerAction (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω) : MulAction fixerGroup Ω where
  smul g x := shiftOn inv (g.val)⁻¹ x
  one_smul x := by
    apply Subtype.ext
    change Automaticity.shift (1 : G)⁻¹ x.val = x.val
    rw [inv_one,shift_one]
  mul_smul g h x := by
    apply Subtype.ext
    change Automaticity.shift (g.val * h.val)⁻¹ x.val =
      Automaticity.shift (g.val)⁻¹ (Automaticity.shift (h.val)⁻¹ x.val)
    rw [mul_inv_rev,shift_mul]

theorem invariant_probability [MeasurableSpace Ω] [BorelSpace Ω]
    (ne : Ω.Nonempty) (compact : IsCompact Ω)
    (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ h ∈ fixerGroup, ∀ A : Set Ω, μ (shiftOn inv h ⁻¹' A) = μ A := by
  let : CompactSpace Ω := isCompact_iff_compactSpace.mp compact
  let : Nonempty Ω := ne.to_subtype
  let : TopologicalSpace fixerGroup := ⊥
  let : DiscreteTopology fixerGroup := discreteTopology_bot _
  let : TauCeti.Amenable fixerGroup := TauCeti.amenable_iff_hasFoelnerSets.mpr fixerGroup_foelner
  let : MulAction fixerGroup Ω := fixerAction inv
  let : ContinuousSMul fixerGroup Ω :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_shiftOn inv g.val⁻¹⟩
  obtain ⟨μ,hp,hr,hinv,_⟩ :=
    TauCeti.Amenable.exists_isProbabilityMeasure_regular_smulInvariantMeasure (G := fixerGroup) Ω
  refine ⟨μ,hp,hr,?_⟩
  intro h hh A
  have e := measure_preimage_smul μ (⟨h,hh⟩ : fixerGroup)⁻¹ A
  change μ (shiftOn inv (h⁻¹)⁻¹ ⁻¹' A) = μ A at e
  rwa [inv_inv] at e

end Automaticity.Line
