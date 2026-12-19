import Collatz.Community.Ledger.Zero81LiveClasses
namespace CollatzConjecture.Zero81MarkedTransfers
open Zero81HeightThreeCells Zero81RankPurchases TriplingNineStackedThree
open private shared_bottom_ge from Collatz.Community.Ledger.ThreeDeepShiftRank
open private price_helper lower_helper lower_caller upper_helper upper_caller from Collatz.Community.Ledger.ThreeHeightFourTransferRank
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

theorem budget57 (k : ℕ) : let b:=244+576*k
    81*(57*b) ≤ ThreeHeightSixRank.W b := by
  let b:=244+576*k
  have bot : Bottom b := Or.inl (by unfold b;omega)
  have non : b%144≠91 := by unfold b;omega
  have old : ThreeHeightFourTransferRank.W b=57*ThreeSharedEndpointRank.W b := by
    delta ThreeHeightFourTransferRank.W;apply ite_eq_right;exact fun h=>non h.1
  calc 81*(57*b)=57*(81*b) := by ring
       _ ≤ 57*ThreeSharedEndpointRank.W b := Nat.mul_le_mul_left 57 (shared_bottom_ge b bot)
       _ = ThreeHeightFourTransferRank.W b := old.symm
       _ ≤ ThreeHeightFourNineRank.W b := by delta ThreeHeightFourNineRank.W;split <;> omega
       _ ≤ ThreeAllRowsDropRank.W b := by delta ThreeAllRowsDropRank.W;split <;> omega
       _ ≤ ThreeDeepShiftRank.W b := by delta ThreeDeepShiftRank.W;split;exact le_rfl;exact Nat.le_mul_of_pos_left _ (by decide)
       _ ≤ ThreeCompanionSevenRank.W b := by delta ThreeCompanionSevenRank.W;split;exact le_rfl;exact Nat.le_mul_of_pos_left _ (by decide)
       _ ≤ ThreeHeightSixRank.W b := by delta ThreeHeightSixRank.W;split;exact le_rfl;exact Nat.le_mul_of_pos_left _ (by decide)

def helper (t : ℕ) := 627787+4718592*t

theorem price (t : ℕ) : ThreeHeightSixRank.W (helper t)=81*helper t := by
  let d:=helper t
  have row : d%144=91 := by unfold d helper;omega
  have safe := Zero81LiveClasses.safe_of_residue d (by unfold d helper;omega)
  obtain ⟨m,nine⟩:=safe
  have n64 : ¬64∣3*d-1 := by rintro ⟨i,e⟩;unfold d helper at e;omega
  have n7 : ¬2^7∣3*d-1 := fun h=>n64 ((by decide : 64∣2^7).trans h)
  have n12 : ¬2^12∣3*d-1 := fun h=>n64 ((by decide : 64∣2^12).trans h)
  have n21 : ¬2^21∣3*d-1 := fun h=>n64 ((by decide : 64∣2^21).trans h)
  have h6 : ¬ThreeHeightSixGateCertificates.Height6 d := fun h=>n64 h.2.1
  have c7 : ThreeCompanionSevenRank.Cheap7 d := Or.inr (Or.inl ⟨row,n7,m,nine⟩)
  have deep : ThreeDeepShiftRank.Cheap d := Or.inr (Or.inl ⟨row,n7,m,nine⟩)
  change ThreeHeightSixRank.W d=81*d
  delta ThreeHeightSixRank.W
  rw [ite_eq_left ⟨c7,h6⟩]
  delta ThreeCompanionSevenRank.W
  rw [ite_eq_left c7]
  delta ThreeDeepShiftRank.W
  rw [ite_eq_left deep]
  delta ThreeAllRowsDropRank.W
  rw [ite_eq_left (Or.inr (Or.inl ⟨row,n12,m,nine⟩))]
  delta ThreeHeightFourNineRank.W
  rw [ite_eq_left (Or.inr (Or.inl ⟨row,n21,m,nine⟩))]
  exact price_helper t

theorem marked {w : Cell} (ok : good w=true) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (n : ℕ) (mark : C w n%82944=11035) (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B w n)) :
    P (B w n)↔P (9*B w n-1) := by
  let t:=C w n/82944
  have split:=Nat.mod_add_div (C w n) 82944
  rw [mark] at split
  have e : C w n=11035+82944*t := split.symm
  have cost : helper t<57*(C w n) := by rw [e];unfold helper;omega
  have cap : 81*(57*B w n)≤ThreeHeightSixRank.W (B w n) := by rw [physical];exact budget57 _
  have small := (values ok n).2.1
  have cheap : ThreeHeightSixRank.W (helper t)<ThreeHeightSixRank.W (B w n) := by
    rw [price]
    exact (Nat.mul_lt_mul_of_pos_left (cost.trans (Nat.mul_lt_mul_of_pos_left small (by decide))) (by decide)).trans_le cap
  have buy:=below (helper t) (by unfold helper;omega) (by unfold helper;omega) cheap
  apply transfer ok inv n
  rw [e]
  exact (lower_caller inv t).trans ((lower_helper inv t).symm.trans
    (buy.trans ((upper_helper inv t).trans (upper_caller inv t).symm)))

def More (b : ℕ) : Prop := ∃ w n,good w=true ∧ b=B w n ∧ (Safe (C w n) ∨ C w n%82944=11035)
theorem morePaid {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {b : ℕ} (hit : More b)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P b) : P b↔P (9*b-1) := by
  obtain ⟨w,n,ok,rfl,s|m⟩:=hit
  · exact successor ok inv n s below
  · exact marked ok inv n m below
#print axioms budget57
#print axioms price
#print axioms marked
#print axioms morePaid
end CollatzConjecture.Zero81MarkedTransfers
