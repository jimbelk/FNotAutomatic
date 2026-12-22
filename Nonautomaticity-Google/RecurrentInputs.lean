import FiniteTrajectories

/-! Section 4. Prefixes of an arbitrary infinite word. The only hypotheses
on the ray are the two segment bounds and finite dyadic trajectories. -/
noncomputable section
namespace Automaticity.Line
open Set Filter FReal

def rayElement (w : ℕ → S) (i : ℕ) : G := ev (rayPrefix w i)

def rayValue (w : ℕ → S) (t : ℝ) (i : ℕ) : ℝ := run (rayElement w i) t

def SegmentBounds (w : ℕ → S) (N : ℕ) : Prop :=
  ∀ a b, Excursion N ((rayPrefix w b).drop a)

def FiniteDyadicTrajectories (w : ℕ → S) : Prop :=
  ∀ t : ℝ, Dyadic t → (range (rayValue w t)).Finite

def recurrentInputs (w : ℕ → S) : Set ℝ :=
  {t | Dyadic t ∧ ∃ᶠ i in atTop, ∃ z : ℤ, rayValue w t i = z}

def frequentInputs (w : ℕ → S) (E : Set ℝ) : Set ℝ :=
  {t | Dyadic t ∧ ∃ᶠ i in atTop, rayValue w t i ∈ E}

variable {w : ℕ → S} {N : ℕ} {a b t : ℝ}

theorem rayElement_succ (w : ℕ → S) (i : ℕ) :
    rayElement w (i+1) = rayElement w i * letter (w i) :=
  pathVertex_succ (fun _ => w) i

theorem rayValue_succ (w : ℕ → S) (t : ℝ) (i : ℕ) :
    rayValue w t (i+1) = act (w i).val (rayValue w t i) := by
  unfold rayValue
  rw [rayElement_succ,run_mul]
  rfl

theorem rayValue_dyadic (w : ℕ → S) (ht : Dyadic t) (i : ℕ) :
    Dyadic (rayValue w t i) := run_dyadic ht _

theorem rayValue_strictMono (w : ℕ → S) (i : ℕ) :
    StrictMono (fun t => rayValue w t i) := (run (rayElement w i)).strictMono

theorem int_dyadic (z : ℤ) : Dyadic (z : ℝ) := ⟨0,grid_int z 0⟩

/-- At one common late index a finite selection must fit injectively into T. -/
theorem finite_of_eventual_injection {α β : Type*} {U : Set α} {T : Set β}
    (hT : T.Finite) (f : ℕ → α → β) (inj : ∀ i, Function.Injective (f i))
    (late : ∀ x ∈ U, ∀ᶠ i in atTop, f i x ∈ T) : U.Finite := by
  by_contra hi
  obtain ⟨s,sub,fin,card⟩ := Set.Infinite.exists_subset_ncard_eq hi (T.ncard + 1)
  have e : ∀ᶠ i in atTop, ∀ x ∈ s, f i x ∈ T :=
    fin.eventually_all.mpr fun x hx => late x (sub hx)
  obtain ⟨i,hi⟩ := e.exists
  have le := ncard_le_ncard_of_injOn (f i) hi (inj i).injOn hT
  omega

/-- The scarcity assertion also holds for arbitrary finite real target sets. -/
theorem scarce_inputs (seg : SegmentBounds w N) {E : Set ℝ} (fin : E.Finite) :
    (frequentInputs w E).Finite := by
  let R (y : ℝ) := |y| + (N:ℝ) + 4
  have grid := fin.biUnion fun y _ => finite_grid (depth y + N) (-(R y)) (R y)
  apply finite_of_eventual_injection grid (fun i t => rayValue w t i)
    (fun i => (rayValue_strictMono w i).injective)
  rintro t ⟨ht,visits⟩
  have vf : ∃ᶠ i in atTop, ∃ y ∈ E, rayValue w t i = y :=
    visits.mono fun i h => ⟨_,h,rfl⟩
  obtain ⟨y,hy,fy⟩ := fin.frequently_exists.mp vf
  have bound := return_bounds (x := fun _ => w) seg ht fy
  filter_upwards [bound] with i hi
  exact mem_iUnion₂.mpr ⟨y,hy,abs_le.mp hi.2,(rayValue_dyadic w ht i).depth_le.mp hi.1⟩

theorem scarce_integers (seg : SegmentBounds w N) {Z : Set ℤ} (fin : Z.Finite) :
    {t | Dyadic t ∧ ∃ᶠ i in atTop, ∃ z ∈ Z, rayValue w t i = (z : ℝ)}.Finite := by
  apply (scarce_inputs seg (fin.image (fun z : ℤ => (z:ℝ)))).subset
  rintro t ⟨ht,h⟩
  refine ⟨ht,h.mono ?_⟩
  rintro i ⟨z,hz,e⟩
  exact ⟨z,hz,e.symm⟩

theorem interval_image_bounds (fin : FiniteDyadicTrajectories w) (a b : ℝ) :
    ∃ L U : ℝ, ∀ t ∈ Icc a b, ∀ i, rayValue w t i ∈ Icc L U := by
  obtain ⟨L,hL⟩ := (fin _ (int_dyadic ⌊a⌋)).bddBelow
  obtain ⟨U,hU⟩ := (fin _ (int_dyadic ⌈b⌉)).bddAbove
  refine ⟨L,U,?_⟩
  intro t ht i
  have mono := (rayValue_strictMono w i).monotone
  exact ⟨(hL (mem_range_self i)).trans (mono ((Int.floor_le a).trans ht.1)),
    (mono (ht.2.trans (Int.le_ceil b))).trans (hU (mem_range_self i))⟩

theorem recurrentInputs_locally_finite (seg : SegmentBounds w N)
    (fin : FiniteDyadicTrajectories w) (a b : ℝ) :
    (recurrentInputs w ∩ Icc a b).Finite := by
  obtain ⟨L,U,h⟩ := interval_image_bounds fin a b
  apply (scarce_inputs seg (finite_grid 0 L U)).subset
  rintro t ⟨⟨ht,hv⟩,hab⟩
  refine ⟨ht,hv.mono ?_⟩
  rintro i ⟨z,hz⟩
  exact ⟨h t hab i,hz.symm ▸ grid_int z 0⟩

end Automaticity.Line
