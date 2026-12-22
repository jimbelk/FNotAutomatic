import GeometricPumping
import Divergence

/-! Exceptional states are thin along some interval subgroup. -/
noncomputable section
namespace Automaticity.Line
open FReal Set

def Compared (L : Language S) (K : G → ℕ) : Prop :=
  ∀ u ∈ L, ∀ w ∈ L,
    hausdorffLE letter (prefixSet letter u) (prefixSet letter w) (K ((ev u)⁻¹ * ev w))

def pumped (a u b v z : Word) (n : ℕ) :=
  a ++ copies u n ++ b ++ copies v n ++ z

theorem pumped_value (a u b v z : Word) (n : ℕ) :
    ev (pumped a u b v z n) = ev a * (ev u ^ n * ev b * ev v ^ n) * ev z := by
  have e (x y : Word) : ev (x ++ y) = ev x * ev y := val_append _ _ _
  simp only [pumped,e,ev_copies,mul_assoc]

theorem pumped_cut (a u b v z : Word) (n : ℕ) :
    ev a * ev u ^ n ∈ prefixSet letter (pumped a u b v z n) := by
  have p := prefix_boundary letter (a ++ copies u n) (b ++ copies v n ++ z)
  rw [val_append,show val letter (copies u n) = ev u ^ n from ev_copies u n] at p
  simpa only [pumped,List.append_assoc] using p

theorem common_difference {I : Cell} {a₁ a₂ u b v z : Word} {m : ℕ}
    (p : Pump I (ev u) (ev b) (ev v) m)
    (s : confined ((ev a₁)⁻¹ * ev a₂) I.inside) (n : ℕ) :
    (ev (pumped a₁ u b v z n))⁻¹ * ev (pumped a₂ u b v z n) =
      (ev z)⁻¹ * ((ev a₁)⁻¹ * ev a₂) * ev z := by
  let t := ev u ^ n * ev b * ev v ^ n
  have comm : Commute ((ev a₁)⁻¹ * ev a₂) t :=
    confined_mul s (fun _ hx => p.fixes n (Ioo_subset_Icc_self hx))
  rw [pumped_value,pumped_value]
  change (ev a₁ * t * ev z)⁻¹ * (ev a₂ * t * ev z) = _
  calc
    _ = (ev z)⁻¹ * t⁻¹ * (((ev a₁)⁻¹ * ev a₂) * t) * ev z := by group
    _ = _ := by rw [comm.eq]; group

theorem compare_pumped {L : Language S} {K : G → ℕ} (comp : Compared L K)
    {I : Cell} {a₁ a₂ u b v z : Word} {m : ℕ}
    (p : Pump I (ev u) (ev b) (ev v) m)
    (s : confined ((ev a₁)⁻¹ * ev a₂) I.inside)
    (h₁ : ∀ n, pumped a₁ u b v z n ∈ L)
    (h₂ : ∀ n, pumped a₂ u b v z n ∈ L) : ev a₁ = ev a₂ := by
  by_contra ne
  have nz : (ev a₁)⁻¹ * ev a₂ ≠ 1 := fun eq => ne (inv_mul_eq_one.mp eq)
  let H := (ev z)⁻¹ * ((ev a₁)⁻¹ * ev a₂) * ev z
  obtain ⟨n,d⟩ := divergent p s nz (K H + overhead a₂ u b v z)
  have close := (comp _ (h₁ n) _ (h₂ n)).1
  rw [common_difference p s] at close
  obtain ⟨g,hg,dist⟩ := close _ (pumped_cut a₁ u b v z n)
  obtain ⟨c,t,bc,bt,eq⟩ := cut_pumped letter flipLetter flip_value hg
  apply d c bc
  have bound := wordBall_mul letter dist (wordBall_symm letter flipLetter flip_value _ _ bt)
  rw [eq] at bound
  have e : (ev a₁ * ev u ^ n)⁻¹ * (ev a₂ * c * t) * t⁻¹ =
      (ev u ^ n)⁻¹ * ((ev a₁)⁻¹ * ev a₂) * c := by group
  rw [e] at bound
  exact bound

variable {Q : Type} (M : DFA S Q)
def access (q : Q) : Set G := {g | ∃ a, M.eval a = q ∧ ev a = g}

def Thin (T : Set G) : Prop :=
  ∃ l r : ℝ, l < r ∧ ∀ f ∈ T, ∀ g ∈ T, confined (f⁻¹ * g) (Ioo l r) → f = g

theorem pull_interval (g : G) (l r : ℝ) :
    run g '' Ioo (run g⁻¹ l) (run g⁻¹ r) ⊆ Ioo l r := by
  rintro _ ⟨x,hx,rfl⟩
  have a := (run g).strictMono hx.1
  have b := (run g).strictMono hx.2
  rw [run_cancel'] at a b
  exact ⟨a,b⟩

theorem thin_of_continuation {K : G → ℕ} (comp : Compared M.accepts K)
    {q : Q} (has : HasContinuation M q) : Thin (access M q) := by
  obtain ⟨r,u,b,v,z,I,m,h⟩ := has
  refine ⟨run (ev r)⁻¹ I.left, run (ev r)⁻¹ I.right,
    (run (ev r)⁻¹).strictMono I.lt,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨a',ha',rfl⟩ s
  have acc (y : Word) (hy : M.eval y = q) (n : ℕ) :
      pumped (y ++ r) u b v z n ∈ M.accepts := by
    have e : pumped (y ++ r) u b v z n =
        y ++ (r ++ copies u n ++ b ++ copies v n ++ z) := by simp [pumped]
    rw [e]
    change M.evalFrom M.start (y ++ _) ∈ M.accept
    unfold DFA.eval at hy
    rw [run_append,hy]
    exact h.accepts n n
  have conj := confined_conj (ev r) s
  have confined' : confined ((ev (a ++ r))⁻¹ * ev (a' ++ r)) I.inside := by
    have e : (ev (a ++ r))⁻¹ * ev (a' ++ r) = (ev r)⁻¹ * ((ev a)⁻¹ * ev a') * ev r := by
      simp only [ev,val_append,mul_inv_rev,mul_assoc]
    rw [e]
    exact Set.Subset.trans conj (pull_interval (ev r) I.left I.right)
  have eq := compare_pumped comp h.pump confined' (acc a ha) (acc a' ha')
  simp only [ev,val_append,mul_left_inj] at eq
  exact eq

theorem comparison [Fintype Q] {K : G → ℕ} (comp : Compared M.accepts K)
    {q : Q} (bad : Exceptional M (Excursion (Fintype.card Q ^ 2)) q) :
    Thin (access M q) := thin_of_continuation M comp (geometric_pumping M bad)

end Automaticity.Line
