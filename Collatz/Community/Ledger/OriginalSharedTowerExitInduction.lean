import Collatz.Community.Ledger.OriginalSharpTowerPhaseBlocks
import Collatz.Community.Ledger.OriginalSharpTowerOptimalExit
import Collatz.Community.Ledger.OriginalSharpTowerOtherPhase
import Collatz.Community.Ledger.WidePaidSeparation

/-! # Opposite first-exit behaviour on the same fourth-residual block

The same odd-run length occurs with both possible odd cofactor phases.
On one phase the first affordable meeting at the canonical fee has
exact excess 58. On the other, every affordable visit by that clock
has excess growing with the block scale.
-/
namespace CollatzConjecture.OriginalSharedTowerExitInduction

open Function
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper)
open OriginalSharpTowerThirdDescent (Contact)
open OriginalSharpTowerFirstExit (exitClock)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
local notation "T" => shortcutStep
set_option Elab.async false

theorem phases (L : ℕ) : ∃ m>L,∃ A>L,∃ B>L, A≠B ∧ S A ∧ Residual4 A ∧ S B ∧ Residual4 B ∧
    (∀ {F lag : ℕ},196609≤F → F≤276745 → (Contact A F lag (exitClock m) ↔ 58≤lag)) ∧
    (∀ {F lag : ℕ},196609≤F → F≤276745 → 58≤lag → lag+2≤10*m →
      IsLeast {s | Contact A F lag s} (exitClock m)) ∧
    (∀ {s y j : ℕ},s≤exitClock m → 0<y → 155670*y≤B → T^[j] y=T^[s] (upper B) → s+10*m≤j+1) := by
  have estimate:=WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23
  obtain ⟨m,size,all⟩:=OriginalSharpTowerPhaseBlocks.simultaneous estimate L
  obtain ⟨A,highA,u,w,p,a,alignA,phaseA⟩:=all 3 (by decide)
  obtain ⟨B,highB,v,z,q,b,alignB,phaseB⟩:=all 1 (by decide)
  have different : A≠B := by
    rintro rfl
    have same : w=z := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<4^(OriginalSharpTowerPairDescent.laps m))
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2^38) (alignA.symm.trans alignB)
    omega
  refine ⟨m,size,A,highA,B,highB,different,a.fifty.site.sparse,a.fifty.site.residual,b.fifty.site.sparse,
    b.fifty.site.residual,fun low high=>OriginalSharpTowerOptimalExit.exact_lag p alignA phaseA low high,
    fun low high enough room=>OriginalSharpTowerOptimalExit.first p alignA phaseA low high enough room,
    fun scope yp paid hit=>OriginalSharpTowerOtherPhase.through_exit q alignB phaseB yp paid scope hit⟩

#print axioms phases
end CollatzConjecture.OriginalSharedTowerExitInduction
