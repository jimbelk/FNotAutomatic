import PumpGeometry
import BlockCuts

noncomputable section
namespace Automaticity.Line
open FReal Set MulOpposite

def confined (f : G) (D : Set ℝ) := Supported (unop f) D

theorem confined_stable {f : G} {D : Set ℝ} (p : confined f D) :
    MapsTo (run f) D D := by
  intro x hx
  by_cases move : act (unop f) x = x
  · change act (unop f) x ∈ D
    rwa [move]
  · exact p (support_stable move)

theorem confined_mul {f h : G} {D : Set ℝ} (p : confined f D)
    (q : ∀ x ∈ D, run h x = x) : Commute f h := by
  have d : Disjoint (support (unop f)) (support (unop h)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hy (q x (p hx))
  change f*h = h*f
  apply unop_injective
  exact (commute_disjoint d).eq.symm

theorem confined_conj {f : G} (g : G) {D : Set ℝ} (p : confined f D) :
    confined (g⁻¹ * f * g) (run g '' D) := by
  unfold confined Supported
  rw [unop_mul,unop_mul,unop_inv,← mul_assoc,support_conj]
  exact image_mono p

/-- A comparison boundary is affine on the initial cell, independently
of how far the other path has progressed through its return cycle. -/
theorem boundary_affine {I : Cell} {u b w : Word} {a n : ℕ} {c : G}
    (p : Pump I (ev u) (ev b) (ev w) a) (h : Boundary letter u b w n c) :
    AffOn (run c) I.closed := by
  rcases h with ⟨j,_,rfl⟩ | ⟨j,hj,rfl⟩
  · change AffOn (run (ev (copies u j))) _
    rw [ev_copies]
    exact p.affine j
  · change AffOn (run (ev (copies u n) * ev b * ev (copies w j))) _
    rw [ev_copies,ev_copies]
    exact p.back_affine hj

/-- An interior break survives both changes of coordinates. -/
theorem transported_break {f g c : G} {I : Cell} {x : ℝ}
    (p : confined f I.inside) (hx : x ∈ I.inside) (br : x ∈ breaks (unop f))
    (left : AffOn (run g) I.closed) (right : AffOn (run c) I.closed) :
    run g x ∈ breaks (unop (g⁻¹ * f * c)) := by
  have rg : Regular (unop g) x := regular_of_affine left hx
  have rc : Regular (unop c) (act (unop f) x) :=
    regular_of_affine right (confined_stable p hx)
  rw [unop_mul,unop_mul,unop_inv,← mul_assoc]
  change act (unop g) x ∈ _
  rw [break_pre rg.inv,act_inv,break_post rc]
  exact br

theorem finite_break_bound (T : Set G) (ht : T.Finite) :
    ∃ n : ℕ, ∀ f ∈ T, ∀ y ∈ breaks (unop f), depth y ≤ n ∧ |y| < (n:ℝ) := by
  let B := ⋃ f ∈ T, breaks (unop f)
  have hb : B.Finite := ht.biUnion fun g _ => (break_data (unop g)).1
  obtain ⟨m,hm⟩ := (hb.image depth).bddAbove
  obtain ⟨b,hb'⟩ := (hb.image (fun x => |x|)).bddAbove
  obtain ⟨k,hk⟩ := exists_nat_gt b
  refine ⟨max m k,?_⟩
  intro f hf y hy
  have mem : y ∈ B := mem_iUnion.mpr ⟨f,mem_iUnion.mpr ⟨hf,hy⟩⟩
  exact ⟨(hm ⟨y,mem,rfl⟩).trans (le_max_left _ _),
    ((hb' ⟨y,mem,rfl⟩).trans_lt hk).trans_le (Nat.cast_le.mpr (le_max_right _ _))⟩

/-- The selected vertex on the first path eventually escapes all
possible comparison boundaries on the second path, uniformly in the cut. -/
theorem divergent {I : Cell} {u b w : Word} {a : ℕ} {f : G}
    (p : Pump I (ev u) (ev b) (ev w) a) (s : confined f I.inside) (ne : f ≠ 1)
    (R : ℕ) :
    ∃ n : ℕ, ∀ c, Boundary letter u b w n c →
      ¬ wordBall letter ((ev u ^ n)⁻¹ * f * c) R := by
  have nz : unop f ≠ 1 := fun e => ne (unop_injective e)
  obtain ⟨x,hx,hb⟩ := interior_break s nz
  obtain ⟨n,hn⟩ := finite_break_bound _ (wordBall_finite letter R)
  refine ⟨n,?_⟩
  intro c bc h
  have z := transported_break s hx hb (p.affine n) (boundary_affine p bc)
  have le := hn _ h _ z
  rcases p.escapes n hx ((break_data _).2 _ hb) with d | t
  · exact (not_le_of_gt d) le.1
  · exact (not_lt_of_ge t) le.2

end Automaticity.Line
