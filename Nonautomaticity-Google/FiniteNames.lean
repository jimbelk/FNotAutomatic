import TwoTapes

/-! Regular pruning for a rational equality relation. Only delete an
identity block when its deletion is itself accepted. This keeps at least
one shortest representative. Pumping the equality machine on a one-tape
interval bounds all surviving representatives of each fixed element. -/
namespace Automaticity.Async
variable {A G Q : Type} [Group G] {v : A → G} {L : Language A}

def loops (v : A → G) (k : ℕ) : Set (List A) :=
  {b | b.length ≤ k ∧ b ≠ [] ∧ val v b = 1}

def removable (v : A → G) (L : Language A) (k : ℕ) : Language A :=
  {w | ∃ b ∈ loops v k, ∃ p s, p ++ b ++ s = w ∧ p ++ s ∈ L}

def pruned (v : A → G) (L : Language A) (k : ℕ) := L ⊓ (removable v L k)ᶜ

theorem same_state (D : DFA A Q) {p r : List A} (h : D.eval p = D.eval r) (s : List A) :
    p ++ s ∈ D.accepts ↔ r ++ s ∈ D.accepts := by
  unfold DFA.eval at h
  rw [DFA.mem_accepts,DFA.mem_accepts]
  unfold DFA.eval
  rw [run_append,run_append,h]

theorem regular_pruned [Finite A] (v : A → G) (hl : L.IsRegular) (k : ℕ) :
    (pruned v L k).IsRegular := by
  refine hl.inf (Language.IsRegular.compl ?_)
  have hf : (loops v k).Finite := (List.finite_length_le A k).subset fun _ h => h.1
  let U (b : List A) : Language A := {w | ∃ p s, p ++ b ++ s = w ∧ p ++ s ∈ L}
  apply regular_union hf U
  intro b _
  obtain ⟨Q,inst,D,e⟩ := hl
  let T (p : List A) : Language A := {s | p ++ s ∈ L}
  have ht (p : List A) : (T p).IsRegular := regular_tail p ⟨Q,inst,D,e⟩
  have he (p r : List A) (h : D.eval p = D.eval r) (s : List A) :
      s ∈ ({b} : Language A) * T p ↔ s ∈ ({b} : Language A) * T r := by
    have eq : T p = T r := by
      ext t
      change p ++ t ∈ L ↔ r ++ t ∈ L
      rw [← e]
      exact same_state D h t
    rw [eq]
  apply regular_congr (regular_split D (fun p => ({b} : Language A) * T p)
    (fun p => (regular_word b).mul (ht p)) he)
  intro w
  constructor
  · rintro ⟨p,t,rfl,h⟩
    obtain ⟨u,hu,s,hs,rfl⟩ := Language.mem_mul.mp h
    change u = b at hu
    subst u
    exact ⟨p,s,List.append_assoc _ _ _,hs⟩
  · rintro ⟨p,s,rfl,h⟩
    exact ⟨p,b ++ s,(List.append_assoc _ _ _).symm,Language.mem_mul.mpr ⟨b,rfl,s,h,rfl⟩⟩

theorem covers_pruned (hc : covers v L) (k : ℕ) : covers v (pruned v L k) := by
  classical
  intro g
  have ex : ∃ n : ℕ, ∃ u ∈ L, val v u = g ∧ u.length = n := by
    obtain ⟨u,hu,e⟩ := hc g
    exact ⟨_,u,hu,e,rfl⟩
  obtain ⟨u,hu,e,el⟩ := Nat.find_spec ex
  refine ⟨u,⟨hu,?_⟩,e⟩
  rintro ⟨b,⟨_,hb,hv⟩,p,s,rfl,hs⟩
  have h : val v (p ++ s) = g := by simpa [hv] using e
  have le := Nat.find_min' ex (m := (p ++ s).length) ⟨_,hs,h,rfl⟩
  have := List.length_pos_of_ne_nil hb
  simp only [List.length_append] at le el
  omega

/-- Among n+1 full consecutive chunks one must emit no second-tape
letter when only n of those letters occur. -/
theorem long_run (k n : ℕ) (z : List (A ⊕ A))
    (hl : k * (n+1) ≤ z.length) (hr : (tape₂ z).length ≤ n) :
    ∃ p t s, z = p ++ t ++ s ∧ t.length = k ∧ tape₂ t = [] := by
  induction n generalizing z with
  | zero =>
    simp at hl hr
    refine ⟨[],z.take k,z.drop k,by simp,by simp [hl],?_⟩
    have h := congrArg tape₂ (List.take_append_drop k z)
    rw [tape₂_append,hr,List.append_eq_nil_iff] at h
    exact h.1
  | succ n ih =>
    rw [Nat.mul_succ] at hl
    by_cases h : tape₂ (z.take k) = []
    · exact ⟨[],z.take k,z.drop k,by simp,by rw [List.length_take,min_eq_left (by omega)],h⟩
    have he := congrArg (fun u => (tape₂ u).length) (List.take_append_drop k z)
    simp only [tape₂_append,List.length_append] at he
    have := List.length_pos_of_ne_nil h
    obtain ⟨p,t,s,e,ht,et⟩ := ih (z.drop k) (by rw [List.length_drop]; omega) (by omega)
    refine ⟨z.take k ++ p,t,s,?_,ht,et⟩
    rw [List.append_assoc,List.append_assoc,← List.append_assoc p,e.symm,List.take_append_drop]


theorem pump_one_tape [Fintype Q] (D : DFA (A ⊕ A) Q)
    {z : List (A ⊕ A)} (hz : z ∈ D.accepts)
    (hl : Fintype.card Q * ((tape₂ z).length + 1) ≤ z.length) :
    ∃ p b s, z = p ++ b ++ s ∧ p ++ s ∈ D.accepts ∧ tape₂ b = [] ∧
      (tape₁ b).length ≤ Fintype.card Q ∧ tape₁ b ≠ [] := by
  obtain ⟨p,t,s,rfl,ht,et⟩ := long_run _ _ z hl le_rfl
  obtain ⟨q,a,b,c,rfl,le,ne,ha,_,hc⟩ :=
    D.evalFrom_split ht.ge (s := D.eval p) rfl
  have eb : tape₂ b = [] := by
    simp only [tape₂_append,List.append_eq_nil_iff] at et
    exact et.1.2
  have l := tape_lengths b
  rw [eb,List.length_nil,Nat.add_zero] at l
  refine ⟨p ++ a,b,c ++ s,by simp [List.append_assoc],?_,eb,by omega,?_⟩
  · rw [DFA.mem_accepts] at hz ⊢
    unfold DFA.eval at hz ha hc ⊢
    rw [run_append D D.start,run_append D D.start] at hz
    rw [run_append D D.start,run_append D D.start,ha,run_append,hc]
    exact hz
  · intro h
    rw [h] at l
    exact ne (List.length_eq_zero_iff.mp l.symm)

theorem finite_names [Finite A] [Fintype Q] (D : DFA (A ⊕ A) Q)
    (spec : ∀ u w, multRel v L 1 u w ↔ ∃ z ∈ D.accepts, tape₁ z = u ∧ tape₂ z = w)
    (hc : covers v L) (g : G) :
    {u | u ∈ pruned v L (Fintype.card Q) ∧ val v u = g}.Finite := by
  obtain ⟨w,hw,ew⟩ := hc g
  apply (List.finite_length_le A (Fintype.card Q * (w.length + 1))).subset
  rintro u ⟨⟨hu,keep⟩,eu⟩
  obtain ⟨z,hz,rfl,rfl⟩ := (spec u w).mp ⟨hu,hw,by rw [mul_one,eu,ew]⟩
  change (tape₁ z).length ≤ _
  by_contra! h
  have len := tape_lengths z
  obtain ⟨p,b,s,rfl,hs,eb,le,ne⟩ := pump_one_tape D hz (by omega)
  have old := (spec _ _).mpr ⟨_,hs,rfl,rfl⟩
  have eq : val v (tape₁ (p ++ b ++ s)) = val v (tape₁ (p ++ s)) := by
    rw [eu,← ew,← mul_one (val v (tape₁ (p ++ s))),old.2.2]
    simp [eb]
  simp only [tape₁_append,val_append] at eq
  have idb : val v (tape₁ b) = 1 :=
    (mul_right_cancel eq |> mul_eq_left.mp)
  exact keep ⟨tape₁ b,⟨le,ne,idb⟩,tape₁ p,tape₁ s,by simp,by
    rw [← tape₁_append]; exact old.1⟩

end Automaticity.Async
