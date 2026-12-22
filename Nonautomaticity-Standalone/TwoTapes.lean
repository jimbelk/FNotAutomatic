import RegularCoding

/-! A rational relation is read by a finite automaton over the disjoint
union of two copies of the alphabet. Either head can move independently.
The more general presentation by finite-state runs emitting word pairs
is reduced to this one, including silent transitions. -/
namespace Automaticity.Async
variable {A B G : Type} [Group G]

def fstOut : A ⊕ A → List A
  | .inl a => [a]
  | .inr _ => []

def sndOut : A ⊕ A → List A
  | .inl _ => []
  | .inr a => [a]

def tape₁ (z : List (A ⊕ A)) := z.flatMap fstOut
def tape₂ (z : List (A ⊕ A)) := z.flatMap sndOut

@[simp] theorem tape₁_append (p s : List (A ⊕ A)) :
    tape₁ (p ++ s) = tape₁ p ++ tape₁ s := List.flatMap_append
@[simp] theorem tape₂_append (p s : List (A ⊕ A)) :
    tape₂ (p ++ s) = tape₂ p ++ tape₂ s := List.flatMap_append

theorem tape_lengths (z : List (A ⊕ A)) :
    (tape₁ z).length + (tape₂ z).length = z.length := by
  induction z with
  | nil => rfl
  | cons c z ih =>
    cases c <;> simp [tape₁,tape₂,fstOut,sndOut] at * <;> omega

def Rational (R : List A → List A → Prop) : Prop :=
  ∃ T : Language (A ⊕ A), T.IsRegular ∧
    ∀ u w, R u w ↔ ∃ z ∈ T, tape₁ z = u ∧ tape₂ z = w

def serial (f g : B → List A) (b : B) : List (A ⊕ A) :=
  (f b).map Sum.inl ++ (g b).map Sum.inr

theorem serial_tapes (f g : B → List A) (z : List B) :
    tape₁ (z.flatMap (serial f g)) = z.flatMap f ∧
    tape₂ (z.flatMap (serial f g)) = z.flatMap g := by
  have one (u : List A) : tape₁ (u.map (Sum.inl : A → A ⊕ A)) = u ∧
      tape₂ (u.map (Sum.inl : A → A ⊕ A)) = [] := by
    induction u <;> simp_all [tape₁,tape₂,fstOut,sndOut]
  have two (u : List A) : tape₁ (u.map (Sum.inr : A → A ⊕ A)) = [] ∧
      tape₂ (u.map (Sum.inr : A → A ⊕ A)) = u := by
    induction u <;> simp_all [tape₁,tape₂,fstOut,sndOut]
  induction z with
  | nil => exact ⟨rfl,rfl⟩
  | cons b z ih =>
    simp only [List.flatMap_cons,serial,tape₁_append,tape₂_append,
      (one (f b)).1,(one (f b)).2,(two (g b)).1,(two (g b)).2,
      List.append_nil,List.nil_append,ih.1,ih.2,and_self]

theorem rational_runs [Finite B] (T : Language B) (h : T.IsRegular)
    (f g : B → List A) {R : List A → List A → Prop}
    (spec : ∀ u w, R u w ↔ ∃ z ∈ T, z.flatMap f = u ∧ z.flatMap g = w) :
    Rational R := by
  refine ⟨coded (serial f g) T,regular_coded _ h,?_⟩
  intro u w
  rw [spec]
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,serial_tapes f g z⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl,rfl⟩
    exact ⟨z,hz,(serial_tapes f g z).1.symm,(serial_tapes f g z).2.symm⟩

def multRel (v : A → G) (L : Language A) (g : G) (u w : List A) : Prop :=
  u ∈ L ∧ w ∈ L ∧ val v u * g = val v w

def covers (v : A → G) (L : Language A) : Prop :=
  ∀ g, ∃ w ∈ L, val v w = g

def generators (v : A → G) : Set G := insert 1 (Set.range v)

/-- No uniqueness, symmetry, or bound on runs is assumed. -/
def RationalStructure (v : A → G) (L : Language A) : Prop :=
  L.IsRegular ∧ covers v L ∧ ∀ g ∈ generators v, Rational (multRel v L g)

def QuasiAutomatic (G : Type) [Group G] : Prop :=
  ∃ (A : Type) (_ : Finite A) (v : A → G) (L : Language A), RationalStructure v L

/-- Restrict one tape to a regular language, then project onto the other. -/
theorem regular_projection [Finite A] {R : List A → List A → Prop}
    (hr : Rational R) {L : Language A} (hl : L.IsRegular) :
    Language.IsRegular {u | ∃ w ∈ L, R u w} := by
  obtain ⟨T,ht,spec⟩ := hr
  apply regular_congr (regular_coded fstOut (ht.inf (regular_pull sndOut hl)))
  intro u
  constructor
  · rintro ⟨z,⟨hz,hw⟩,rfl⟩
    exact ⟨tape₂ z,hw,(spec _ _).mpr ⟨z,hz,rfl,rfl⟩⟩
  · rintro ⟨w,hw,hrw⟩
    obtain ⟨z,hz,rfl,rfl⟩ := (spec _ _).mp hrw
    exact ⟨z,⟨hz,hw⟩,rfl⟩

end Automaticity.Async
