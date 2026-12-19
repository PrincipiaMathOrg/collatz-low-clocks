import Collatz.Community.Ledger.WalletOriginalCoefficient
namespace CollatzConjecture.WalletH1AdditiveTariff
open Row314FootRank (idx factor)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentPointed (fee)
open OriginalMarkedOwner (tariff)
open private live_h1 from Collatz.Community.Ledger.WalletRowOriginalPrice
set_option exponentiation.threshold 1024

theorem grade_one {c : ℕ} (row : c%576=82) (gr : grade (idx c)=1) :
    tariff c ≤ 2^128*c :=by
  have h : tariff c=fee c*c:=ThreeRow314Price.at_open314 (live_h1 c row) (by omega)
  rw [h]
  apply Nat.mul_le_mul_right
  change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c ≤ _
  rw [Row314TwoFamilyPrice.off_six grade (by omega)]
  exact (Row314FlexiblePrice.own_cap grade row).trans (by rw [gr];decide +kernel)

theorem cap {c : ℕ} (res : c%419904=369874) : tariff c ≤ 2^128*c :=by
  apply grade_one (by omega)
  have i : idx c=642:=by unfold idx;rw [res]
  rw [i];decide +kernel

theorem cap557 {c : ℕ} (res : c%419904=320914) : tariff c ≤ 2^128*c :=by
  apply grade_one (by omega)
  have i : idx c=557:=by unfold idx;rw [res]
  rw [i];decide +kernel

#print axioms cap557
end CollatzConjecture.WalletH1AdditiveTariff
