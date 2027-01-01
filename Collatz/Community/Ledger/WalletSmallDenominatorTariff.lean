import Collatz.Community.Ledger.WalletOriginalCoefficient
namespace CollatzConjecture.WalletSmallDenominatorTariff
open OriginalMarkedOwner (tariff)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentPointed (fee)
open ThreeRow224Closed (scale)
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
theorem outside {c:ℕ} (off : ¬(ThreeRow224Price.Live c ∧ c%288=82)) :
    2^640*c ≤ tariff c :=by
  classical
  change _ ≤ ThreeRow314Price.weight scale fee (Row314TariffBottom.ceiling Row314FootRank.high) c
  rw [ThreeRow314Price.at_protected off]
  change _ ≤ Row314TariffBottom.ceiling Row314FootRank.high * (if ThreeRow224Price.Live c then _ else scale^4*ThreeRow303Closed.weight c)
  have cap : 2^640≤Row314TariffBottom.ceiling Row314FootRank.high :=by decide +kernel
  have ps : 0<scale :=by decide +kernel
  split_ifs
  · rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right c (cap.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  · rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (cap.trans (Nat.le_mul_of_pos_right _ (by positivity))) (WalletUniversalStockFloor.old c)
theorem obstruction {c:ℕ} (res : c%288≠82 ∨ c%4608=946) : 2^94*c≤tariff c :=by
  classical
  by_cases active : ThreeRow224Price.Live c ∧ c%288=82
  · have six : c%4608=946 := res.resolve_left (fun h=>h active.2)
    change _ ≤ ThreeRow314Price.weight scale fee (Row314TariffBottom.ceiling Row314FootRank.high) c
    rw [ThreeRow314Price.at_open314 active.1 active.2]
    apply Nat.mul_le_mul_right
    change _ ≤ Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c
    by_cases member : CheapSix c
    · rw [Row314TwoFamilyPrice.low_six grade six member];decide +kernel
    · rw [Row314TwoFamilyPrice.high_six grade six member];decide +kernel
  · exact (Nat.mul_le_mul_right c (by decide +kernel : 2^94 ≤ 2^640)).trans (outside active)
#print axioms obstruction
end CollatzConjecture.WalletSmallDenominatorTariff
