import Collatz.Community.Ledger.OriginalSharpTowerThirdDescent
import Collatz.Community.Ledger.WidePaidSeparation
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # Three decreasing original comparisons on the sharp residual family

The original meeting question is equivalent to the one at a sparse parent
more than 730 times smaller. On the same sites an ordinary affordable
upper path first becomes available at a specified clock for a full range
of allowed excess times.
-/
namespace CollatzConjecture.OriginalSharedTowerThreePairInduction

open Function
open OriginalSinglePairReduction (upper Coupled FromOne)
open OriginalSharpTowerThirdDescent (Descent Contact)
open OriginalSharpTowerFirstExit (exitClock)
open OriginalParentReturnWords (Meet)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
local notation "T" => shortcutStep
set_option Elab.async false

theorem three_pairs (L : ℕ) : ∃ m>L,∃ B>L,∃ C D E, S B ∧ Residual4 B ∧ Descent m B C D E ∧
    Coupled B C ∧ Coupled C D ∧ Coupled D E ∧ (Meet B (upper B) ↔ Meet E (upper E)) ∧ FromOne B E ∧
    (∀ i ≤ B.log2+1,∀ j ≤ B.log2+1,T^[i] B<T^[j] (upper B)) ∧
    (∀ {F lag : ℕ}, 155670≤F → F≤561042 → 76≤lag → lag+2≤10*m →
      IsLeast {s | Contact B F lag s} (exitClock m)) := by
  have estimate:=WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23
  obtain ⟨m,size,B,above,C,D,E,Z,g,exit,_,fees,apart⟩:=OriginalSharpTowerThirdDescent.cofinal estimate
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds L
  have hard:=fees 155670 le_rfl
  obtain ⟨a,b,c,eqn,use⟩:=g.ends
  exact ⟨m,size,B,above,C,D,E,hard.sparse,hard.residual,g,a,b,c,eqn,use,apart,fun f e t r=>exit.least f e t r⟩

#print axioms three_pairs
end CollatzConjecture.OriginalSharedTowerThreePairInduction
