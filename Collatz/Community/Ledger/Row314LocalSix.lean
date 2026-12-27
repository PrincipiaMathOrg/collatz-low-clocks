import Collatz.Community.Ledger.Row314Local314
import Collatz.Community.Ledger.Row314TowerLog

namespace CollatzConjecture.Row314LocalSix
open Row314Local314 (Stock restrict)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old)
open Row314PositiveFloor (Pool)
open Row314CostedPointed (K)
open Row314OwnOneFullGradeTable (grade)
open Row314FootRank (factor low idx)
open Row314RebookedFootprints (Shield)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Donors)
open Row314TwoFamilyIndependentPointed (fee)
open Row314StratifiedPrice (gradeCharge)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
set_option maxRecDepth 80000
set_option maxHeartbeats 59000000
set_option exponentiation.threshold 8192

noncomputable abbrev past := Row314FlexiblePrice.price Shield LowDonors Donors grade

variable {P : ℕ → Prop} {c b M : ℕ}

theorem past_floor (one : c%576=82) : 2^30 ≤ past c := by
  by_cases s : Shield c
  · rw [past,Row314FlexiblePrice.at_low grade one s]
    exact le_rfl
  rw [past,Row314FlexiblePrice.at_grade grade one s]
  exact (by decide +kernel : 2^30 ≤ low*Row314CompSixRank.scale).trans
    (Row314FootRank.factor_ge _)

/-- Only the price of six itself can exceed the comparison factor. -/
theorem ratio (off : c%4608≠946) : fee c ≤ 2^322*past c := by
  by_cases one : c%576=82
  · exact (Row314TowerLog.cap one).trans (by
      change 2^322*2^30 ≤ 2^322*past c
      exact Nat.mul_le_mul_left _ (past_floor one))
  rw [fee,past,Row314TwoFamilyPrice.off_six grade off,
    Row314FlexiblePrice.at_not_one grade one,Row314FlexiblePrice.at_not_one grade one]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem replay (inv : Inv P) (live : Live b) (six : b%4608=946)
    (stock : Stock past P b) : Q P b := by
  obtain ⟨h,rfl⟩ : ∃ h, b=82+288*h := ⟨b/288,by omega⟩
  have earlier := restrict live (by omega) (by decide +kernel :
    0 < Row314TariffBottom.ceiling Row314FootRank.high) stock
  apply Row314RebookCompSix.compSix_paid (S:=Shield) (A:=LowDonors) (X:=Donors)
      (G:=grade) inv _ (by omega : h%16=3) live earlier
  constructor
  · exact fun _ hit => Shield.seed (.inl hit)
  exact Row314GradeFreeSix.replacement
    ⟨fun _ hit => Shield.seed (.inr (.inl hit)),fun _ hit => .inr (.inl hit)⟩ inv

theorem six (inv : Inv P) (pool : Pool P M) (live : Live b) (tag : b%4608=946)
    (cash : K*(2^416*b) < M) : Q P b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    apply replay inv live tag
    intro c active row cheap
    have pe : past b=2^94 := Row314TwoFamilyPrice.old_six grade tag
    rw [pe] at cheap
    by_cases secondary : c%4608=946
    · rw [show past c=2^94 from Row314TwoFamilyPrice.old_six grade secondary] at cheap
      have lt := Nat.lt_of_mul_lt_mul_left cheap
      exact ih _ lt active secondary
        ((Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ lt.le)).trans_lt cash)
    have cost : fee c*c < 2^416*b := by
      refine (Nat.mul_le_mul_right _ (ratio secondary)).trans_lt ?_
      rw [Nat.mul_assoc]
      have h := Nat.mul_lt_mul_of_pos_left cheap (Nat.two_pow_pos 322)
      rw [←Nat.mul_assoc (2^322) (2^94) b,←pow_add] at h
      exact h
    have fp := Row314TwoFamilyPrice.positive Row314TwoFamilyIndependentFootprints.CheapSix
      Row314TwoFamilyIndependentFootprints.Shield LowDonors Donors grade c
    have bound := Row314TowerZero.cap_live active row (le_refl (fee c)) fp
    exact pool _ (by omega) (by omega)
      (bound.trans_lt ((Nat.mul_lt_mul_of_pos_left cost (by decide +kernel)).trans cash))

#print axioms past_floor
#print axioms ratio
#print axioms replay
#print axioms six
end CollatzConjecture.Row314LocalSix
