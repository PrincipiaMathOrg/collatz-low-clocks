import Collatz.Community.Ledger.OriginalSharpTowerArbitraryDescent
import Collatz.Community.Ledger.WidePaidSeparation
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # Arbitrarily strong reduction of the original pair on a cofinal residual family

The two representatives can be required to cost any fixed fraction of
the smallest child's interval and to arrive any fixed number of steps
earlier. Each price and clock requirement may select its own parents.
-/
namespace CollatzConjecture.OriginalSharedTowerArbitraryInduction

open Function
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (Invariant Q upper)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerThirdDescent (Descent)
open OriginalSharpTowerArbitraryDescent (Payment)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false

theorem at_cut {F H B E x y : ℕ} (sp : S E) (p : Payment F H B E x y) (enough : 196609≤F)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P E) :
    (P B ↔ P 1) ∧ (P (upper B) ↔ P 1) ∧ Q P B := by
  have xFee:=(Nat.mul_le_mul_right x enough).trans p.price.1
  have yFee:=(Nat.mul_le_mul_right y enough).trans p.price.2
  have low:=(of_meet inv p.lower.meets).trans
    (OneFamilyStepBridge.labels_of_sparse_below inv sp below p.positive.1 xFee)
  have high:=(of_meet inv p.upper_hit.meets).trans
    (OneFamilyStepBridge.labels_of_sparse_below inv sp below p.positive.2 yFee)
  exact ⟨low,high,low.trans high.symm⟩

theorem arbitrary (F H L : ℕ) : ∃ m>L,∃ B>L,∃ C D E x y,
    S B ∧ Residual4 B ∧ Descent m B C D E ∧ Payment F H B E x y ∧
    (Meet B (upper B) ↔ Meet x y) ∧
    (∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith V P E → Q P B) ∧
    (∀ i ≤ B.log2+1,∀ j ≤ B.log2+1,T^[i] B<T^[j] (upper B)) := by
  obtain ⟨m,ml,B,bl,C,D,E,x,y,sp,res,g,p,apart⟩:=OriginalSharpTowerArbitraryDescent.cofinal
    (WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23) (max F 196609) H L
  have weak : Payment F H B E x y :=
    ⟨p.positive,⟨(Nat.mul_le_mul_right x (le_max_left ..)).trans p.price.1,
      (Nat.mul_le_mul_right y (le_max_left ..)).trans p.price.2⟩,p.lower,p.upper_hit,p.terminal⟩
  exact ⟨m,ml,B,bl,C,D,E,x,y,sp,res,g,weak,p.meeting,
    fun _ inv below=>(at_cut g.sparse.2.2 p (le_max_right ..) inv below).2.2,apart⟩

#print axioms arbitrary
end CollatzConjecture.OriginalSharedTowerArbitraryInduction
