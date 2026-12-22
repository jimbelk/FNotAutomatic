import BlockCuts
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Nat

/-! A box with more positions per coordinate than coordinates cannot
be covered by sets meeting each corresponding line in at most one point. -/
namespace Automaticity
open Fintype
variable {ι : Type} [Fintype ι]

theorem grid_count {m : ℕ} (hm : Fintype.card ι < m)
    (color : (ι → Fin m) → ι)
    (thin : ∀ x y : ι → Fin m, ∀ i, color x = i → color y = i →
      (∀ j, j ≠ i → x j = y j) → x i = y i) : False := by
  classical
  let B (i : ι) := {j : ι // j ≠ i} → Fin m
  let encode (x : ι → Fin m) : Σ i, B i := ⟨color x,fun j => x j.val⟩
  have inj : Function.Injective encode := by
    intro x y h
    have e : color x = color y := congrArg Sigma.fst h
    have he : ∀ j, j ≠ color x → x j = y j := by
      change (⟨color x, fun j => x j.val⟩ : Σ i, B i) =
        ⟨color y,fun j => y j.val⟩ at h
      generalize color x = i at h ⊢
      -- Reconcile the dependent indices by projecting the first component.
      have t : i = color y := congrArg Sigma.fst h
      subst i
      have eq := (Sigma.mk.inj h).2
      intro j hj
      exact congrFun (eq_of_heq eq) ⟨j,hj⟩
    funext j
    by_cases hj : j = color x
    · subst j
      exact thin x y _ rfl e.symm he
    · exact he j hj
  have c (i : ι) : Fintype.card (B i) = m ^ (Fintype.card ι - 1) := by
    unfold B
    rw [Fintype.card_fun,Fintype.card_fin]
    have z := Fintype.card_subtype_compl (fun j => j = i)
    rw [Fintype.card_subtype_eq] at z
    rw [show Fintype.card {j : ι // j ≠ i} = _ from z]
  have bound := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_sigma] at bound
  simp only [c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at bound
  let z : Fin m := ⟨0,by omega⟩
  have pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨color (fun _ => z)⟩
  have eq : m ^ Fintype.card ι = m * m ^ (Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel pos]
  rw [eq] at bound
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (by omega)))) bound

end Automaticity

