import Collatz.Community.Ledger.OriginalSharpTowerObservation
import Collatz.Community.Ledger.OriginalOddTowerSparseGateEntry
import Collatz.Community.Ledger.WidePaidSeparation
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # Sharp fee threshold and the remaining sparse callback

The published arithmetic estimate and request table supply all inputs.
The hard parents at the boundary still have a least-source induction
step. In the original rank, every earlier gate supplying a short upper
contact is forced to be a smaller sparse gate with a sufficiently large tip.
-/
namespace CollatzConjecture.OriginalSharpTowerInduction

open OriginalSharpTowerObservation (Hard FixedAtFour)
open OriginalOddTowerSparseGateEntry (Entry)
open OriginalFiniteGateReduction (Earlier tip original)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
set_option Elab.async false

private theorem estimate : WidePaidDiophantine.CZRational23 :=
  WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23

theorem dichotomy (F : ℕ) : (FixedAtFour F ↔ F≤155669) ∧
    ((∀ L, ∃ B>L, Hard F B) ↔ 155670≤F) :=
  OriginalSharpTowerObservation.dichotomy estimate OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds F

/-- A common cofinal family has the least-source callback at all high
fees and the original-rank restriction on every earlier gate near its upper arm. -/
theorem cofinal (L : ℕ) : ∃ B>L, (∀ F≥155670, Hard F B) ∧
    ∀ {C : ℕ} {a : Bool}, Earlier V B C → Entry B (tip original a C) →
      S C ∧ C<B ∧ B<155670*tip original a C := by
  obtain ⟨B,above,all⟩:=OriginalSharpTowerObservation.all_large_fees estimate
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds L
  have hard:=all 155670 le_rfl
  exact ⟨B,above,all,fun valid short=>OriginalOddTowerSparseGateEntry.sparse_gate
    hard.sparse (by decide : 155670≤196609) hard.window valid short⟩

#print axioms dichotomy
#print axioms cofinal
end CollatzConjecture.OriginalSharpTowerInduction
