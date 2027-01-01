import Collatz.Ledger.PowerReleasedFrontier

/-!
# Physical payments valid across the three-profile and sparse prices

All four payments below are at the address in the certificate. In particular
an old input here cannot acquire a new matched input elsewhere.
-/
namespace CollatzConjecture.PowerUnmarkedFunding
open PowerTariffPaths (Funded)
open Row314CriticalTransfer (Active Inv Link)
open Row314CriticalOriginal (old L)
open Row314ResidualBuyerRank (Source rank)
open Row314CommonRank (Below parent)
open Row314CommonSparse (cost)
open PowerOwnerRelease (Eligible price)
open PowerOwnerTariff (weight)
open PowerThreadPair (Marked)
open ThreeLowPairRank (Q)
open private oneLower from Collatz.Ledger.Row314BatchSiblingCircuits
set_option maxRecDepth 60000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8192

variable {b h d : ℕ} {P : ℕ → Prop}

def Paid (b : ℕ) : Prop := b%576=82 ∧ ¬Marked b ∧ Funded b

theorem any_price (p : Paid b) (X : ℕ → Prop) (inv : Inv P) :
    Below (weight X) P b → Q P b := by
  apply p.2.2 _ (PowerOwnerTariff.ceiling X) _ P inv
  rw [PowerOwnerTariff.unchanged p.2.1,L,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (oneLower b p.1)

theorem original (p : Paid b) (inv : Inv P) : Below old P b → Q P b := by
  apply p.2.2 _ (fun d => (PowerOwnerTariff.monotone Eligible d).trans
    (PowerOwnerTariff.ceiling Eligible d)) _ P inv
  rw [← PowerOwnerTariff.kept (X:=Eligible) (b:=b) (fun q => p.2.1 q.2),
    PowerOwnerTariff.unchanged p.2.1,L,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (oneLower b p.1)

theorem residual (p : Paid b) (inv : Inv P) : Below rank P b → Q P b :=
  (Row314CriticalHead.step inv _).mp (original p inv)

theorem sparse (p : Paid b) (inv : Inv P) : Below cost P b → Q P b :=
  Row314CommonSparse.replay (by have h:=p.1;omega) inv (residual p inv)

theorem released (p : Paid b) (inv : Inv P) : Below price P b → Q P b :=
  any_price p Eligible inv

theorem old_inactive (p : Paid b) : ¬Active old b := by
  rintro ⟨_,P,inv,low,bad⟩
  exact bad (original p inv low)

theorem inactive (p : Paid b) (X : ℕ → Prop) : ¬Active (weight X) b := by
  rintro ⟨_,P,inv,low,bad⟩
  exact bad (any_price p X inv low)

theorem sparse_inactive (p : Paid b) : ¬Active cost b := by
  rintro ⟨_,P,inv,low,bad⟩
  exact bad (sparse p inv low)

theorem not_source (p : Paid (parent h)) : ¬Source h :=
  fun s => old_inactive p (PowerDirectMatch.exact_source.mp s)

theorem no_match {W : ℕ → ℕ} (p : Paid b) : ¬Link W d old b :=
  fun l => old_inactive p l.flip.active

#print axioms any_price
#print axioms original
#print axioms residual
#print axioms sparse
#print axioms released
#print axioms old_inactive
#print axioms inactive
#print axioms sparse_inactive
#print axioms not_source
#print axioms no_match
end CollatzConjecture.PowerUnmarkedFunding
