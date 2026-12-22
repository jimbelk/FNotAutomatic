import EscapeNull

/-! Section 3, Proposition p123-point. Countability is used to get a
single path family for every dyadic input simultaneously. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal MeasureTheory

variable {Ω : Set (Family G S)} {N : ℕ} {K : G → ℕ}

section Measure
variable [MeasurableSpace Ω] [BorelSpace Ω]

theorem measurableSet_finiteTrajectories
    (props : ∀ x ∈ Ω, PathProperties letter (Excursion N) K x) :
    MeasurableSet {x : Ω | ∀ t : ℝ, Dyadic t → FiniteTrajectory x.val t} := by
  let D := {t : ℝ | Dyadic t}
  have : Countable D := countable_dyadic.to_subtype
  have e : {x : Ω | ∀ t : ℝ, Dyadic t → FiniteTrajectory x.val t} =
      ⋂ t : D, {x : Ω | Escapes x.val t.val}ᶜ := by
    ext x
    rw [mem_ofPred_eq,mem_iInter]
    have equiv := fun {t : ℝ} (ht : Dyadic t) =>
      finiteTrajectory_iff_not_escapes (props x.val x.property).2.1 ht
    exact ⟨fun h t => (equiv t.property).mp (h _ t.property),
      fun h t ht => (equiv ht).mpr (h ⟨t,ht⟩)⟩
  rw [e]
  exact MeasurableSet.iInter fun t => (measurableSet_escapes t.property).compl

theorem ae_simultaneous_returns
    (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω)
    (props : ∀ x ∈ Ω, PathProperties letter (Excursion N) K x)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (pres : ∀ h ∈ fixerGroup, ∀ A : Set Ω, μ (shiftOn inv h ⁻¹' A) = μ A) :
    ∀ᵐ x : Ω ∂μ, ∀ t : ℝ, Dyadic t →
      ∃ y, Dyadic y ∧ ∃ᶠ i in atTop, pathPoint x.val t i = y := by
  apply (ae_ball_iff countable_dyadic).mpr
  intro t ht
  have e : ∀ᵐ x : Ω ∂μ, ¬ Escapes x.val t := by
    rw [ae_iff]
    simpa only [not_not] using measure_escapes_zero inv props μ pres ht
  exact e.mono fun _ hx => (not_escapes_iff_frequent ht).mp hx

theorem ae_finiteTrajectories (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω)
    (props : ∀ x ∈ Ω, PathProperties letter (Excursion N) K x)
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (pres : ∀ h ∈ fixerGroup, ∀ A : Set Ω, μ (shiftOn inv h ⁻¹' A) = μ A) :
    ∀ᵐ x : Ω ∂μ, ∀ t : ℝ, Dyadic t → FiniteTrajectory x.val t := by
  filter_upwards [ae_simultaneous_returns inv props μ pres] with x hx t ht
  obtain ⟨_,_,visits⟩ := hx t ht
  exact finiteTrajectory_of_frequent (props _ x.property).2.1 ht visits

theorem measure_finiteTrajectories_one
    (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω)
    (props : ∀ x ∈ Ω, PathProperties letter (Excursion N) K x)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pres : ∀ h ∈ fixerGroup, ∀ A : Set Ω, μ (shiftOn inv h ⁻¹' A) = μ A) :
    μ {x : Ω | ∀ t : ℝ, Dyadic t → FiniteTrajectory x.val t} = 1 :=
  (ae_iff_prob_eq_one (measurableSet_setOfPred.mp (measurableSet_finiteTrajectories props))).mp
    (ae_finiteTrajectories inv props μ pres)

end Measure

/-- Proposition p123-point. The Borel structure and the invariant
probability measure are constructed internally. -/
theorem simultaneous_recurrence (ne : Ω.Nonempty) (compact : IsCompact Ω)
    (inv : ∀ x ∈ Ω, ∀ h, Automaticity.shift h x ∈ Ω)
    (props : ∀ x ∈ Ω, PathProperties letter (Excursion N) K x) :
    ∃ x ∈ Ω, ∀ t : ℝ, Dyadic t → FiniteTrajectory x t := by
  let : MeasurableSpace Ω := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  obtain ⟨μ,hp,_,pres⟩ := invariant_probability ne compact inv
  obtain ⟨x,hx⟩ := (ae_finiteTrajectories inv props μ pres).exists
  exact ⟨x.val,x.property,hx⟩

/-- Direct interface to Section 2, retaining every path-space property. -/
theorem regular_recurrent_path {L : Language S} (hn : RegularNormal letter L)
    (comp : Compared L K) :
    ∃ (N : ℕ) (x : Family G S), PathProperties letter (Excursion N) K x ∧
      ∀ t : ℝ, Dyadic t → FiniteTrajectory x t := by
  obtain ⟨N,Ω,ne,_,compact,inv,props⟩ := regular_path_space hn comp
  obtain ⟨x,hx,hfin⟩ := simultaneous_recurrence ne compact inv props
  exact ⟨N,x,props x hx,hfin⟩

/-- The identity ray with the three properties needed in Section 4.
Each dyadic input has its own finite set of values. -/
theorem regular_recurrent_ray {L : Language S} (hn : RegularNormal letter L)
    (comp : Compared L K) :
    ∃ (N : ℕ) (w : ℕ → S),
      (∀ E : Set G, E.Finite → ∀ᶠ i in atTop, ev (rayPrefix w i) ∉ E) ∧
      (∀ a b, Excursion N ((rayPrefix w b).drop a)) ∧
      ∀ t : ℝ, Dyadic t → (range fun i => run (ev (rayPrefix w i)) t).Finite := by
  obtain ⟨N,x,props,hfin⟩ := regular_recurrent_path hn comp
  exact ⟨N,x 1,props.1,props.2.1,hfin⟩

end Automaticity.Line
