import Collatz.Community.Ledger.WalletSmallDenominatorTariff
namespace CollatzConjecture.WalletSubShieldFloor
open OriginalMarkedOwner (tariff)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentPointed (fee)
open Row314FootRank (low high)
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048

theorem physical {b : ℕ} (cheap : tariff b < 2^30*b) :
    b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b ∧ Row314StratifiedPrice.Floor LowDonors b := by
  classical
  have active : ThreeRow224Price.Live b ∧ b%288=82 := by
    by_contra hn
    exact cheap.not_ge ((Nat.mul_le_mul_right b (by decide +kernel : 2^30≤2^640)).trans
      (WalletSmallDenominatorTariff.outside hn))
  have six : b%4608≠946 := by
    intro hit
    exact cheap.not_ge ((Nat.mul_le_mul_right b (by decide +kernel : 2^30≤2^94)).trans
      (WalletSmallDenominatorTariff.obstruction (Or.inr hit)))
  change ThreeRow314Price.weight _ fee _ b < _ at cheap
  rw [ThreeRow314Price.at_open314 active.1 active.2] at cheap
  have price : fee b < low := by
    by_contra! bad
    exact cheap.not_ge (Nat.mul_le_mul_right b bad)
  unfold fee at price
  rw [Row314TwoFamilyPrice.off_six (b:=b) grade six] at price
  have one : b%576≠82 := by
    intro hit
    by_cases shield : Shield b
    · rw [Row314FlexiblePrice.at_low grade hit shield] at price
      omega
    · rw [Row314FlexiblePrice.at_grade grade hit shield] at price
      have p := Row314FootRank.factor_ge (grade (Row314FootRank.idx b))
      have q : 0<Row314CompSixRank.scale := by decide +kernel
      exact price.not_ge ((Nat.le_mul_of_pos_right low q).trans p)
  rw [Row314FlexiblePrice.at_not_one (b:=b) grade one] at price
  have nr : ¬Row314OwnThreeFourFive.Raised b := by
    intro hit
    rw [Row314StratifiedPrice.at_protected grade hit,Row314FootRank.price,if_pos hit] at price
    have pos : 0<Row314CompSixRank.price b := by
      unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
      split_ifs <;> decide
    exact price.not_ge ((by decide +kernel : low≤high).trans (Nat.le_mul_of_pos_right high pos))
  have row : b%2304=2098 := by
    have res := active.2
    have op := active.1.1
    unfold ThreeLowPairRank.Open at op
    unfold Row314OwnThreeFourFive.Raised at nr
    rcases op with ⟨k,hk,_⟩|⟨i,hi,_⟩|⟨h,hh,off⟩
    · omega
    · omega
    · by_contra fail
      have bits : h%16=11 ∨ h%32=25 := by omega
      rcases bits with h1|h2
      · exact off (Or.inr (Or.inl (by change 128∣56+216*h;omega)))
      · exact off (Or.inl (by change 64∣46+162*h;omega))
  refine ⟨row,nr,?_⟩
  unfold Row314StratifiedPrice.price at price
  rw [if_pos ⟨row,nr⟩] at price
  by_contra miss
  split at price
  · exact price.not_ge (by decide +kernel)
  · split at price <;> exact price.not_ge (by decide +kernel)
#print axioms physical
end CollatzConjecture.WalletSubShieldFloor
