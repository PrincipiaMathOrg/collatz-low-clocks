import Collatz.Community.Ledger.OriginalSharpTowerTerminalDescent
import Collatz.Community.Ledger.WidePaidSeparation
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # Closing the three original reductions at the rank of the last child

Only the gates strictly below E are needed to give both original arms
the label of one. The original ordinary meeting is equivalent to a
meeting between two explicit starts at most E/1031632.
-/
namespace CollatzConjecture.OriginalSharedTowerSettledInduction

open Function
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (Invariant Q upper)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerThirdDescent (Descent)
open OriginalSharpTowerTerminalWallet (Wallet)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private of_meet component refl sym trans from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false

theorem callback {m B C D E v : ℕ} (g : Descent m B C D E) (wallet : Wallet (laps m) E v)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P E) :
    (P B ↔ P 1) ∧ (P (upper B) ↔ P 1) ∧ Q P B := by
  have labels:=g.sparse.2.2
  obtain ⟨l,r⟩:=wallet.original g
  have small : 196609*(2^22*v-1) ≤ E :=
    (Nat.mul_le_mul_right _ (by decide : 196609≤1031632)).trans wallet.price
  have low:=(of_meet inv (show Meet B (1+243*v) from ⟨_,_,l⟩)).trans
    (OneFamilyStepBridge.labels_of_sparse_below inv labels below wallet.order.1
      ((Nat.mul_le_mul_left _ wallet.order.2).trans small))
  have high:=(of_meet inv (show Meet (upper B) (2^22*v-1) from ⟨_,_,r⟩)).trans
    (OneFamilyStepBridge.labels_of_sparse_below inv labels below (wallet.order.1.trans_le wallet.order.2) small)
  exact ⟨low,high,low.trans high.symm⟩

/-- Assuming the ordinary comparisons strictly before E gives ordinary
meetings of both original trajectories with 1. -/
theorem ordinary {m B C D E v : ℕ} (g : Descent m B C D E) (wallet : Wallet (laps m) E v)
    (earlier : ∀ a,0<a → a%9=1 → V a<V E → Meet a (upper a)) :
    Meet 1 B ∧ Meet 1 (upper B) ∧ Meet B (upper B) := by
  have below : TriplingAgreementBelowWith V (Meet 1) E :=
    fun a pos phase price=>of_meet (component 1) (earlier a pos phase price)
  obtain ⟨lo,hi,_⟩:=callback g wallet (component 1) below
  have l:=lo.mpr (refl 1)
  have r:=hi.mpr (refl 1)
  exact ⟨l,r,trans (sym l) r⟩

theorem settled (L : ℕ) : ∃ m>L,∃ B>L,∃ C D E v,
    S B ∧ Residual4 B ∧ Descent m B C D E ∧ Wallet (laps m) E v ∧
    (Meet B (upper B) ↔ Meet (1+243*v) (2^22*v-1)) ∧
    (∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith V P E → Q P B) ∧
    (∀ i ≤ B.log2+1,∀ j ≤ B.log2+1,T^[i] B<T^[j] (upper B)) := by
  obtain ⟨m,size,B,above,C,D,E,v,sp,res,g,w,apart⟩:=OriginalSharpTowerTerminalDescent.cofinal
    (WidePaidInfinitude.integer_estimate_of_CZ CorvajaZannier.rational23) L
  exact ⟨m,size,B,above,C,D,E,v,sp,res,g,w,OriginalSharpTowerTerminalDescent.between g w,
    fun _ inv below=>(callback g w inv below).2.2,apart⟩

#print axioms settled
#print axioms ordinary
end CollatzConjecture.OriginalSharedTowerSettledInduction
