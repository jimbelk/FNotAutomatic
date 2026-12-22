import TwoTapes

/-! Transport the language and each multiplier to a new alphabet.
The group element multiplying on the right is unchanged. -/
namespace Automaticity.Async
variable {A B G : Type} [Group G] {v : A → G} {d : B → G}
    {L : Language A} {f : A → List B} {g : G}

theorem val_coded (ef : ∀ a, val d (f a) = v a) (u : List A) :
    val d (u.flatMap f) = val v u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons,val_append,ef,ih]
    simp [val]

theorem covers_coded (ef : ∀ a, val d (f a) = v a) (hc : covers v L) :
    covers d (coded f L) := by
  intro g
  obtain ⟨w,hw,rfl⟩ := hc g
  exact ⟨_,⟨w,hw,rfl⟩,val_coded ef w⟩

theorem rational_coded [Finite A] (ef : ∀ a, val d (f a) = v a)
    (hr : Rational (multRel v L g)) : Rational (multRel d (coded f L) g) := by
  obtain ⟨T,ht,spec⟩ := hr
  apply rational_runs T ht (fun c => (fstOut c).flatMap f) (fun c => (sndOut c).flatMap f)
  intro x y
  simp only [← List.flatMap_assoc]
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,⟨w,hw,rfl⟩,e⟩
    rw [val_coded ef,val_coded ef] at e
    obtain ⟨z,hz,rfl,rfl⟩ := (spec u w).mp ⟨hu,hw,e⟩
    exact ⟨z,hz,rfl,rfl⟩
  · rintro ⟨z,hz,rfl,rfl⟩
    obtain ⟨hu,hw,e⟩ := (spec (tape₁ z) (tape₂ z)).mpr ⟨z,hz,rfl,rfl⟩
    exact ⟨⟨_,hu,rfl⟩,⟨_,hw,rfl⟩,by rw [val_coded ef,val_coded ef]; exact e⟩

end Automaticity.Async
