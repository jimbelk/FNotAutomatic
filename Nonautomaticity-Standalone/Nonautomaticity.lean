import ObstructionF
import AutomaticBridge
import TextbookAutomaticity
import SyncMachines

/-! Theorem 1 of Automaticity-2026-12-20.tex, in the usual multiplication
of FReal.F. The two machine models each imply rational multipliers. -/
noncomputable section
namespace Automaticity.Line
open FReal Automaticity.Async

theorem standard_surjective : Function.Surjective (val standardLetter) := by
  intro g
  obtain ⟨w,hw⟩ := ev_surjective (toRight g)
  refine ⟨w.map flipLetter,toRight.injective ?_⟩
  rw [← ev_flipWord,flipWord_involutive,hw]

/-- Even arbitrary finite-state interleavings cannot supply all the
multiplier relations of a regular dictionary for F. -/
theorem not_quasi_automatic_F : ¬ QuasiAutomatic F := by
  intro h
  obtain ⟨L,hn,hK⟩ := normal_comparison standardLetter standard_surjective h
  exact obstruction_F L hn hK

theorem not_asynchronously_automatic_F : ¬ AsynchronouslyAutomatic F :=
  fun h => not_quasi_automatic_F (async_quasi h)

theorem not_automatic_F : ¬ Automatic F :=
  fun h => not_quasi_automatic_F (automatic_quasi h)

/-- Theorem 1 (p123-main). Neither conclusion presupposes a choice
of generators or a language of unique representatives. -/
theorem theorem_one : (¬ AsynchronouslyAutomatic F) ∧ (¬ Automatic F) :=
  ⟨not_asynchronously_automatic_F,not_automatic_F⟩

end Automaticity.Line

namespace SemanticAudit
open Automaticity.Line ThompsonGroupVn

theorem noTextbookOnTrees : ¬ Textbook (thompsonFn (Fin 2)) :=
  fun h => not_asynchronously_automatic_F ((textbook_iff _).mp h)

theorem noTextbookOnInterval : ¬ Textbook (thompsonFnIntervalSubgroup 2 le_rfl) :=
  fun h => noTextbookOnTrees
    (transportTextbook (thompsonFnEquivIntervalSubgroup (n:=2) le_rfl).symm h)

theorem noTestOnTrees : ¬ Test (thompsonFn (Fin 2)) :=
  fun h => not_quasi_automatic_F (checkTest h)

theorem noTestOnInterval : ¬ Test (thompsonFnIntervalSubgroup 2 le_rfl) :=
  fun h => noTestOnTrees (transportTest (thompsonFnEquivIntervalSubgroup (n:=2) le_rfl).symm h)

end SemanticAudit

namespace Automaticity.Line
open FReal Automaticity.Async

/-- Theorem 1 with the generator-indexed, partial two-tape definition
of asynchronous automaticity and the padded synchronous definition. -/
theorem theorem_one_textbook : (¬ SemanticAudit.Textbook F) ∧ (¬ Automatic F) :=
  ⟨SemanticAudit.noTextbookOnTrees,not_automatic_F⟩

end Automaticity.Line
