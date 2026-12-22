import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Group.Defs

/-! A compact space obtained by simultaneous approximation on arbitrary finite
sets of coordinates. This version does not require a countability hypothesis. -/
namespace Automaticity
open Set Filter Topology
variable {G A : Type} [Group G] [TopologicalSpace A]

abbrev Family (G A : Type) := G → ℕ → A

def shift (g : G) (x : Family G A) : Family G A := fun f => x (g * f)

theorem continuous_shift (g : G) : Continuous (shift g : Family G A → Family G A) :=
  continuous_pi fun f => continuous_apply (g * f)

omit [TopologicalSpace A] in
@[simp] theorem shift_one (x : Family G A) : shift 1 x = x := by
  ext f n
  simp [shift]

omit [TopologicalSpace A] in
theorem shift_mul (g h : G) (x : Family G A) :
    shift h (shift g x) = shift (g*h) x := by
  ext f n
  simp [shift, mul_assoc]

variable (base : Family G A) (good : G → ℕ → Prop)

def approxSet (E : Finset G) (n : ℕ) : Set (Family G A) :=
  {x | ∃ g, x = shift g base ∧ ∀ f ∈ E, good (g*f) n}

def limits : Set (Family G A) :=
  ⋂ p : Finset G × ℕ, closure (approxSet base good p.1 p.2)

theorem limits_closed : IsClosed (limits base good) :=
  isClosed_iInter fun _ => isClosed_closure

theorem limits_nonempty [Finite A]
    (mono : ∀ g n m, n ≤ m → good g m → good g n)
    (avoid : ∀ (E : Finset G) n, ∃ g, ∀ f ∈ E, good (g*f) n) :
    (limits base good).Nonempty := by
  classical
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
  · intro p q
    refine ⟨(p.1 ∪ q.1, max p.2 q.2), closure_mono ?_, closure_mono ?_⟩
    · rintro x ⟨g, rfl, hg⟩
      exact ⟨g, rfl, fun f hf => mono _ _ _ (le_max_left _ _)
        (hg f (Finset.mem_union_left _ hf))⟩
    · rintro x ⟨g, rfl, hg⟩
      exact ⟨g, rfl, fun f hf => mono _ _ _ (le_max_right _ _)
        (hg f (Finset.mem_union_right _ hf))⟩
  · intro p
    obtain ⟨g,hg⟩ := avoid p.1 p.2
    exact ⟨shift g base, subset_closure ⟨g, rfl, hg⟩⟩
  · exact fun _ => isClosed_closure.isCompact
  · exact fun _ => isClosed_closure

theorem limits_shift {x : Family G A} (hx : x ∈ limits base good) (h : G) :
    shift h x ∈ limits base good := by
  classical
  apply mem_iInter.mpr
  rintro ⟨E,n⟩
  have he := mem_iInter.mp hx (E.image (h * ·), n)
  apply closure_minimal _ (isClosed_closure.preimage (continuous_shift h)) he
  rintro z ⟨g,rfl,hg⟩
  apply subset_closure
  refine ⟨g*h, shift_mul g h base, ?_⟩
  intro f hf
  rw [mul_assoc]
  exact hg _ (Finset.mem_image_of_mem _ hf)

variable [DiscreteTopology A]

omit [Group G] in
theorem agree_near (x : Family G A) (f : G) (n : ℕ) :
    ∀ᶠ z in 𝓝 x, ∀ i < n, z f i = x f i := by
  induction n with
  | zero => exact Eventually.of_forall fun _ i hi => by omega
  | succ n ih =>
    have ct : Continuous (fun z : Family G A => z f n) := (continuous_apply n).comp (continuous_apply f)
    have he : ∀ᶠ z in 𝓝 x, z f n = x f n :=
      ct.continuousAt (x := x)
        (isOpen_discrete {x f n} |>.mem_nhds rfl)
    filter_upwards [ih, he] with z hz en i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact hz _ h
    · exact en

/-- Simultaneously copy two arbitrary prefixes from a sufficiently good translate. -/
theorem limits_copy {x : Family G A} (hx : x ∈ limits base good)
    (f h : G) (n : ℕ) :
    ∃ g, good (g*f) n ∧ good (g*h) n ∧
      (∀ i < n, base (g*f) i = x f i) ∧ (∀ i < n, base (g*h) i = x h i) := by
  classical
  have hc := mem_iInter.mp hx ({f,h}, n)
  obtain ⟨z, ⟨g,rfl,hg⟩, hf, hh⟩ :=
    ((mem_closure_iff_frequently.mp hc).and_eventually
      ((agree_near x f n).and (agree_near x h n))).exists
  exact ⟨g, hg f (by simp), hg h (by simp), hf, hh⟩
end Automaticity


