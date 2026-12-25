import Collatz.Community.Ledger.Zero81RankPurchases

namespace CollatzConjecture.PureEvenRow303Price
open Zero81RankPurchases ThreeHeightFourNineRank TriplingNineStackedThree
open private low303 from Collatz.Community.Ledger.ThreeHeightFourTransferRank

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

theorem donorRowOf (c : ℕ) (row : c%144=91) (not64 : ¬64 ∣ 3*c-1)
    (feePhase : c/144%8≠5) : MersenneFiveWords.normal c ∧ c%9=1 := by
  constructor
  · exact Or.inr ⟨row, fun bad => not64 ((by decide : 64∣2^23).trans bad), feePhase⟩
  · omega

theorem successorPriceOf (c : ℕ) (row : c%144=91) (not64 : ¬64 ∣ 3*c-1)
    (feePhase : c/144%8≠5) (safe : Safe c) :
    ThreeHeightSixRank.W c=81*c := by
  obtain ⟨mark,nine⟩:=safe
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
  rw [e,low303 i ih,residueRank_303,ite_eq_right feePhase]

theorem bothFeesOf (c : ℕ) (row : c%144=91) (not64 : ¬64 ∣ 3*c-1)
    (feePhase : c/144%8≠5) (safe : Safe c) :
    EvenCoverActualParent.W c=81000*c ∧ ThreeHeightSixRank.W c=81*c :=
  ⟨MersenneAdjacentPrice.exact_fee (donorRowOf c row not64 feePhase).1,
    successorPriceOf c row not64 feePhase safe⟩

/-- The even-index row includes both unmarked low-fee phases modulo 64. -/
theorem bothFees (c : ℕ) (phase : c%288=91) (safe : Safe c) :
    EvenCoverActualParent.W c=81000*c ∧ ThreeHeightSixRank.W c=81*c := by
  apply bothFeesOf c (by omega) _ (by omega) safe
  rintro ⟨t,e⟩
  omega

/-- Check the finite tariff phases of an affine donor once per period. -/
theorem safe_affine_period (c dc period : ℕ) (pos : 0<period)
    (periodic : 248832 ∣ dc*period)
    (cells : ∀ i : Fin period, Safe (c+dc*i.val)) (q : ℕ) : Safe (c+dc*q) := by
  have expand : c+dc*q = c+dc*(q%period)+(dc*period)*(q/period) := by
    calc
      c+dc*q = c+dc*(q%period+period*(q/period)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have same : (c+dc*q)%248832 = (c+dc*(q%period))%248832 := by
    rw [expand, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd periodic]
    simp
  obtain ⟨mark, nine⟩ := cells ⟨q%period, Nat.mod_lt _ pos⟩
  constructor
  · intro bad
    have sub := congrArg (fun n : ℕ => n%82944) same
    rw [Nat.mod_mod_of_dvd _ (by decide : 82944∣248832),
      Nat.mod_mod_of_dvd _ (by decide : 82944∣248832)] at sub
    exact mark (sub.symm.trans bad)
  · intro bad
    unfold ThreeHeightFourNineRank.Nine at bad nine
    rw [same] at bad
    exact nine bad

#print axioms donorRowOf
#print axioms successorPriceOf
#print axioms bothFeesOf
#print axioms bothFees
#print axioms safe_affine_period
end CollatzConjecture.PureEvenRow303Price
