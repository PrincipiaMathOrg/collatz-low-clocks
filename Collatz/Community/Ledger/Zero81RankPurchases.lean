import Collatz.Community.Ledger.Zero81HeightThreeCells
import Collatz.Community.Ledger.ThreeHeightSixFullRank
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.Zero81RankPurchases
open Zero81HeightThreeCells TriplingNineStackedThree
open ThreeHeightFourNineRank (Nine)
open private low303 from Collatz.Community.Ledger.ThreeHeightFourTransferRank
open private earlier_floor from Collatz.Community.Ledger.ThreeHeightSixFullRank
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

theorem original {w : Cell} (ok : good w=true) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (n : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B w n)) : P (B w n)↔P (9*B w n-1) := by
  obtain ⟨pos,small,unit,dc,bc⟩:=values ok n
  apply transfer ok inv n
  apply below _ pos unit
  rw [MersenneAdjacentPrice.exact_fee dc,MersenneAdjacentPrice.exact_fee bc]
  exact Nat.mul_lt_mul_of_pos_left small (by decide)

def Safe (x : ℕ) : Prop := x%82944≠11035 ∧ ¬Nine x

theorem successorPrice (c : ℕ) (phase : c%1152=91 ∨ c%1152=667) (safe : Safe c) :
    ThreeHeightSixRank.W c=81*c := by
  obtain ⟨mark,nine⟩:=safe
  have row : c%144=91 := by omega
  have not64 : ¬64∣3*c-1 := by rintro ⟨t,e⟩;omega
  have not128 : ¬2^7∣3*c-1 := fun h=>not64 ((by decide : 64∣2^7).trans h)
  have not12 : ¬2^12∣3*c-1 := fun h=>not64 ((by decide : 64∣2^12).trans h)
  have not21 : ¬2^21∣3*c-1 := fun h=>not64 ((by decide : 64∣2^21).trans h)
  have cheap : ThreeCompanionSevenRank.Cheap7 c := Or.inr (Or.inl ⟨row,not128,mark,nine⟩)
  have low : ThreeDeepShiftRank.Cheap c := Or.inr (Or.inl ⟨row,not128,mark,nine⟩)
  have h6 : ¬ThreeHeightSixGateCertificates.Height6 c := fun h=>not64 h.2.1
  delta ThreeHeightSixRank.W
  rw [ite_eq_left ⟨cheap,h6⟩]
  delta ThreeCompanionSevenRank.W
  rw [ite_eq_left cheap]
  delta ThreeDeepShiftRank.W
  rw [ite_eq_left low]
  delta ThreeAllRowsDropRank.W
  rw [ite_eq_left (Or.inr (Or.inl ⟨row,not12,mark,nine⟩))]
  delta ThreeHeightFourNineRank.W
  rw [ite_eq_left (Or.inr (Or.inl ⟨row,not21,mark,nine⟩))]
  delta ThreeHeightFourTransferRank.W
  rw [ite_eq_left ⟨row,not21,mark⟩]
  let i:=c/144
  have e : c=91+144*i := by unfold i;omega
  have ih : ¬2^21∣272+432*i := by
    have eq : 272+432*i=3*c-1 := by omega
    rw [eq];exact not21
  have ii : i%8≠5 := by unfold i;omega
  rw [e,low303 i ih,residueRank_303,ite_eq_right ii]

theorem floor (c : ℕ) (bot : Bottom c) : 81*c≤ThreeHeightSixRank.W c := by
  apply (earlier_floor c bot).trans
  delta ThreeHeightSixRank.W
  split
  · exact le_rfl
  · exact Nat.le_mul_of_pos_left _ (by decide)

theorem successor {w : Cell} (ok : good w=true) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (n : ℕ) (safe : Safe (C w n)) (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B w n)) :
    P (B w n)↔P (9*B w n-1) := by
  obtain ⟨pos,small,unit,_,_⟩:=values ok n
  obtain ⟨_,_,_,_,base,step,_⟩:=of_decide_eq_true ok
  have ds : w.dc*n%1152=0 := by rw [Nat.mul_mod,step];simp
  have modc : C w n%1152=w.c%1152 := by unfold C;rw [Nat.add_mod,ds];simp
  have bot : Bottom (B w n) := Or.inl (by rw [physical];omega)
  apply transfer ok inv n
  apply below _ pos unit
  rw [successorPrice _ (modc ▸ base) safe]
  exact (Nat.mul_lt_mul_of_pos_left small (by decide : 0<81)).trans_le (floor _ bot)

def Removed (x : ℕ) : Prop := ∃ w n,good w=true ∧ x=B w n ∧ Safe (C w n)

theorem row224 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ k, ¬2^8∣56+72*k → TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
       (P (244+288*k)↔P (9*(244+288*k)-1))) ↔
    (∀ k, ¬2^8∣56+72*k → ¬Removed (244+288*k) → TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
       (P (244+288*k)↔P (9*(244+288*k)-1))) := by
  constructor
  · intro all k lo _;exact all k lo
  · intro narrow k lo budget
    by_cases cut : Removed (244+288*k)
    · obtain ⟨w,n,ok,eq,safe⟩:=cut
      rw [eq] at budget ⊢;exact successor ok inv n safe budget
    · exact narrow k lo cut budget

theorem remaining {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n↔P (9*n-1))) ↔
    ((∀ k, ¬2^8∣56+72*k → ¬Removed (244+288*k) → TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
       (P (244+288*k)↔P (9*(244+288*k)-1))) ∧
     (∀ i, ¬2^6∣272+432*i → i%576≠76 → ¬Nine (91+144*i) → TriplingAgreementBelowWith ThreeHeightSixRank.W P (91+144*i) →
       (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
     (∀ h, ¬ (2^6∣46+162*h ∨ 2^7∣56+216*h ∨ ∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
       TriplingAgreementBelowWith ThreeHeightSixRank.W P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1)))) :=
  (ThreeHeightSixRank.residue_agreement_iff_remaining inv).trans (and_congr_left' (row224 inv))
#print axioms original
#print axioms successorPrice
#print axioms successor
#print axioms remaining
end CollatzConjecture.Zero81RankPurchases
