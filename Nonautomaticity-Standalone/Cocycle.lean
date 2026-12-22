import LineSpace

/-! Section 3, Lemma `p123-cocycle` of Automaticity-2026-12-20.tex.
The depth difference is taken in ℤ. The finite-support assertion is
restricted to dyadic inputs; the algebraic identities hold on all ℝ. -/
noncomputable section
namespace Automaticity.Line
open FReal Set MulOpposite

def cocycle (g : G) (t : ℝ) : ℤ :=
  (depth (run g t) : ℤ) - (depth t : ℤ) + exponent (unop g) t

/-- Right-action convention: first apply g, then h. -/
theorem cocycle_mul (g h : G) (t : ℝ) :
    cocycle (g*h) t = cocycle g t + cocycle h (run g t) := by
  have slope : exponent (unop (g*h)) t =
      exponent (unop h) (run g t) + exponent (unop g) t := exponent_mul _ _ _
  simp only [cocycle,run_mul,slope]
  ring

@[simp] theorem cocycle_one (t : ℝ) : cocycle 1 t = 0 := by
  have h := cocycle_mul (1 : G) 1 t
  simp only [one_mul,run_one] at h
  omega

theorem cocycle_inv (g : G) (t : ℝ) :
    cocycle g⁻¹ (run g t) = -cocycle g t := by
  have h := cocycle_mul g g⁻¹ t
  rw [mul_inv_cancel,cocycle_one] at h
  omega

theorem cocycle_of_fixed {g : G} {t : ℝ} (fix : run g t = t) :
    cocycle g t = exponent (unop g) t := by
  simp [cocycle,fix]

/-- The sign needed for shifting an escaping trajectory by a fixer. -/
theorem cocycle_inv_of_fixer {g : G} {t : ℝ} (fix : run g t = t)
    (slope : exponent (unop g) t = 1) : cocycle g⁻¹ t = -1 := by
  have h := cocycle_inv g t
  rw [fix,cocycle_of_fixed fix,slope] at h
  exact h

theorem cocycle_x₀ {t : ℝ} (ht : Dyadic t) : cocycle (op x₀) t = 0 := by
  change (depth (act x₀ t) : ℤ) - (depth t : ℤ) + exponent x₀ t = 0
  rw [depth_x₀ t ht,exponent_x₀]
  omega

theorem cocycle_x₀_inv {t : ℝ} (ht : Dyadic t) : cocycle (op x₀⁻¹) t = 0 := by
  change (depth (act x₀⁻¹ t) : ℤ) - (depth t : ℤ) + exponent x₀⁻¹ t = 0
  rw [depth_x₀_inv t ht,exponent_x₀_inv]
  omega

theorem cocycle_x₁ {t : ℝ} (ht : Dyadic t) :
    cocycle (op x₁) t = if t = 0 then 1 else 0 := by
  change (depth (act x₁ t) : ℤ) - (depth t : ℤ) + exponent x₁ t = _
  rw [depth_x₁ ht,exponent_x₁]
  by_cases hi : 0 < t ∧ t < 1
  · have hd : 0 < depth t := (unitCell 0).lt_depth (by simpa using hi) ht
    rw [ite_eq_left hi,ite_eq_left ⟨hi.1.le,hi.2⟩,ite_eq_right hi.1.ne']
    omega
  by_cases h0 : t = 0
  · subst t
    norm_num
  have hj : ¬ (0 ≤ t ∧ t < 1) := fun h => hi ⟨lt_of_le_of_ne h.1 (fun e => h0 e.symm),h.2⟩
  rw [ite_eq_right hi,ite_eq_right hj,ite_eq_right h0]
  omega

theorem cocycle_x₁_inv {t : ℝ} (ht : Dyadic t) :
    cocycle (op x₁⁻¹) t = if t = 0 then -1 else 0 := by
  change (depth (act x₁⁻¹ t) : ℤ) - (depth t : ℤ) + exponent x₁⁻¹ t = _
  rw [depth_x₁_inv ht,exponent_x₁_inv]
  by_cases hi : 0 < t ∧ t < 2
  · rw [ite_eq_left hi,ite_eq_left ⟨hi.1.le,hi.2⟩,ite_eq_right hi.1.ne']
    omega
  by_cases h0 : t = 0
  · subst t
    norm_num
  have hj : ¬ (0 ≤ t ∧ t < 2) := fun h => hi ⟨lt_of_le_of_ne h.1 (fun e => h0 e.symm),h.2⟩
  rw [ite_eq_right hi,ite_eq_right hj,ite_eq_right h0]
  omega

/-- On a dyadic trajectory only a visit to zero can contribute a
nonzero increment from a standard letter. -/
theorem cocycle_letter_zero (s : S) {t : ℝ} (ht : Dyadic t) (hne : t ≠ 0) :
    cocycle (letter s) t = 0 := by
  obtain ⟨s,hs⟩ := s
  rcases hs with rfl|rfl|rfl|rfl
  · exact cocycle_x₀ ht
  · exact cocycle_x₀_inv ht
  · simpa [letter,hne] using cocycle_x₁ ht
  · simpa [letter,hne] using cocycle_x₁_inv ht

/-- Support on the dyadics, not on all real inputs. -/
def cocycleSupport (g : G) : Set ℝ := {t | Dyadic t ∧ cocycle g t ≠ 0}

theorem cocycleSupport_mul_subset (g h : G) :
    cocycleSupport (g*h) ⊆ cocycleSupport g ∪ (run g) ⁻¹' cocycleSupport h := by
  intro t ht
  obtain ⟨hd,hne⟩ := ht
  rw [cocycle_mul] at hne
  by_cases e : cocycle g t = 0
  · right
    exact ⟨run_dyadic hd g,by simpa [e] using hne⟩
  · left
    exact ⟨hd,e⟩

theorem cocycleSupport_letter (s : S) : cocycleSupport (letter s) ⊆ {0} := by
  intro t ht
  by_contra hn
  exact ht.2 (cocycle_letter_zero s ht.1 (by simpa using hn))

/-- The finite-support conclusion of the paper's cocycle lemma. -/
theorem cocycleSupport_finite (g : G) : (cocycleSupport g).Finite := by
  obtain ⟨w,rfl⟩ := ev_surjective g
  induction w with
  | nil => simp [ev,val,cocycleSupport]
  | cons s w ih =>
    have eq : ev (s::w) = letter s * ev w := by simp [ev,val]
    rw [eq]
    have hs := (Set.finite_singleton (0 : ℝ)).subset (cocycleSupport_letter s)
    have hp := ih.preimage (run (letter s)).injective.injOn
    exact (hs.union hp).subset (cocycleSupport_mul_subset _ _)

theorem cocycle_finite_support (g : G) : Set.Finite {t : ℝ | Dyadic t ∧ cocycle g t ≠ 0} :=
  cocycleSupport_finite g

/-- Uniform exceptional set for any finite collection of possible comparison
corrections (in particular, a word ball). -/
theorem cocycle_finite_exception_set {B : Set G} (hB : B.Finite) :
    Set.Finite {t : ℝ | Dyadic t ∧ ∃ g ∈ B, cocycle g t ≠ 0} := by
  apply (hB.biUnion (fun g _ => cocycleSupport_finite g)).subset
  rintro t ⟨ht,g,hg,hn⟩
  exact Set.mem_iUnion₂.mpr ⟨g,hg,⟨ht,hn⟩⟩

end Automaticity.Line
