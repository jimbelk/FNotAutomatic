import PathMeasure

/-! Borel events on the path space. Every predicate of a fixed prefix
defines an open set. The tail predicates below use countable operations. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal MeasureTheory

variable {Ω : Set (Family G S)} [MeasurableSpace Ω] [BorelSpace Ω]

theorem measurableSet_pathVertex (i : ℕ) (p : G → Prop) :
    MeasurableSet {x : Ω | p (pathVertex x.val i)} := by
  have ho : IsOpen {x : Family G S | p (pathVertex x i)} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    filter_upwards [agree_near x 1 i] with y hy
    change p (ev (rayPrefix (y 1) i))
    rw [rayPrefix_eq hy le_rfl]
    exact hx
  exact (ho.preimage (continuous_subtype_val (p := fun x => x ∈ Ω))).measurableSet

theorem measurableSet_eventually_nat {X : Type*} [MeasurableSpace X] (p : ℕ → X → Prop)
    (hp : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | ∀ᶠ i in atTop, p i x} := by
  have e : {x | ∀ᶠ i in atTop, p i x} = ⋃ m : ℕ, ⋂ i : ℕ, ⋂ _ : m ≤ i, {x | p i x} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_iInter,eventually_atTop]
  rw [e]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => hp i

theorem measurableSet_escapes {t : ℝ} (ht : Dyadic t) :
    MeasurableSet {x : Ω | Escapes x.val t} := by
  let D := {y : ℝ | Dyadic y}
  have : Countable D := countable_dyadic.to_subtype
  have e : {x : Ω | Escapes x.val t} =
      ⋂ y : D, {x : Ω | ∀ᶠ i in atTop, pathPoint x.val t i ≠ y.val} := by
    ext x
    rw [mem_ofPred_eq,escapes_iff ht,mem_iInter]
    exact ⟨fun h y => h y.val y.property,fun h y hy => h ⟨y,hy⟩⟩
  rw [e]
  refine MeasurableSet.iInter fun y => measurableSet_eventually_nat
    (fun i (x : Ω) => pathPoint x.val t i ≠ y.val) ?_
  exact fun i => measurableSet_pathVertex i (fun g => run g t ≠ y.val)

theorem measurableSet_stabilizes (t : ℝ) (z : ℤ) :
    MeasurableSet {x : Ω | Stabilizes x.val t z} :=
  measurableSet_eventually_nat (fun i (x : Ω) => cocycle (pathVertex x.val i) t = z)
    (fun i => measurableSet_pathVertex i (fun g => cocycle g t = z))

theorem measurableSet_escapeSlice {t : ℝ} (ht : Dyadic t) (z : ℤ) :
    MeasurableSet {x : Ω | EscapeSlice x.val t z} :=
  (measurableSet_escapes ht).inter (measurableSet_stabilizes t z)

end Automaticity.Line
