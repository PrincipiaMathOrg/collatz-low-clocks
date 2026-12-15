import Collatz.Community.Ledger.HeightThreeDyadicCover
import Collatz.Community.Ledger.ThreeHeightSixFullRank
import Collatz.Community.Ledger.EvenCoverActualParent
namespace CollatzConjecture.HeightThreeCurrentWallet
open TriplingNineStackedThree Function HeightThreeDyadicCover
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private cap cap_bound earlier_floor from Collatz.Community.Ledger.ThreeHeightSixFullRank
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

private theorem cap_all (c : ℕ) : ThreeHeightSixRank.W c≤(cap*152*weight 5)*c := by
  have localCap : rank c≤152*weight 5*c := by
    unfold rank
    split
    · have h:=Nat.mul_le_mul_right c (rank_cap c)
      nlinarith only [h,Nat.zero_le (weight 5*c)]
    · exact le_of_eq (by ring)
  exact (cap_bound c).trans ((Nat.mul_le_mul_left cap localCap).trans_eq (by ring))

theorem wallet {b x : ℕ} {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (bot : Bottom b) (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P b)
    (pos : 0<x) (cost : 2^500*x<b) : P x ↔ P 1 := by
  have floor : b≤ThreeHeightSixRank.W b := by
    have orig:=earlier_floor b bot
    have fb : b≤ThreeCompanionSevenRank.W b := by omega
    unfold ThreeHeightSixRank.W
    split
    · exact fb
    · exact fb.trans (Nat.le_mul_of_pos_left _ (by decide +kernel))
  apply EvenCoverActualParent.wallet inv below pos
  intro k fit
  calc
    _ ≤ _ := cap_all _
    _ ≤ (cap*152*weight 5)*(196609*x) := Nat.mul_le_mul_left _ fit.le
    _ = (cap*152*weight 5*196609)*x := by ring
    _ ≤ 2^500*x := Nat.mul_le_mul_right x (by decide +kernel)
    _ < _ := cost.trans_le floor

private theorem label {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem positive (k x : ℕ) (hx : 0<x) : 0<shortcutStep^[k] x := by
  have h:=PureExitOdds.lower k x
  have hp:0<3^PureExitOdds.odds k x*x := by positivity
  by_contra! zero
  rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at h
  omega

/-- Pays both sides of the original comparison using the current, unscaled Below. -/
theorem pay {n j : ℕ} {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (large : 256≤n) (yes : accepts n j)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+576*j)) :
    P (244+576*j) ↔ P (9*(244+576*j)-1) := by
  have bot : Bottom (244+576*j) := Or.inl (by omega)
  obtain ⟨p,q⟩:=prices large yes
  have finish (x : ℕ) (pos : 0<x) (price : 2^500*shortcutStep^[100*n] x<244+576*j) :
      P x ↔ P 1 := (label inv (100*n) x).trans (wallet inv bot below (positive _ x pos) price)
  obtain ⟨l,r⟩:=arms j
  have a:=label inv 6 (244+576*j)
  have b:=label inv 6 (9*(244+576*j)-1)
  rw [l] at a
  rw [r] at b
  exact (a.trans (finish _ (by omega) p)).trans (b.trans (finish _ (by omega) q)).symm

#print axioms wallet
#print axioms pay
end CollatzConjecture.HeightThreeCurrentWallet
