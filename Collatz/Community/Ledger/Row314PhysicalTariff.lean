import Collatz.Community.Ledger.Row314LocalSix

namespace CollatzConjecture.Row314PhysicalTariff
open Row314Local314 (Stock restrict)
open Row314Physical224 (Supply)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool)
open Row314CostedPointed (K)
open Row314OwnOneFullGradeTable (grade)
open Row314OwnThreeFourFive (Raised price)
open Row314TwoFamilyIndependentPointed (fee)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
set_option maxRecDepth 92000
set_option maxHeartbeats 68000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b c M H : ℕ}

def charge (b : ℕ) : ℕ :=
  if Raised b then 2^448*price b else if b%2304=2098 then 2^448 else 2^416

theorem bound (b : ℕ) : charge b ≤ 2^448*price b := by
  unfold charge
  split
  · exact le_rfl
  next off =>
    rw [price,if_neg off]
    split <;> decide +kernel

theorem low (b : ℕ) : 2^416 ≤ charge b := by
  unfold charge price Row314OwnFourFive.price
  split_ifs <;> decide +kernel

theorem high (b : ℕ) : charge b ≤ 2^551 :=
  (bound b).trans ((Nat.mul_le_mul_left _ (Row314OwnThreeFourFive.bounded b)).trans
    (by decide +kernel))

theorem tariff : Row314CompFiveHigh.Tariff charge (2^416) := by
  have off (x) (q : Row314CompFiveHigh.Ordinary x) : ¬Raised x := by
    unfold Row314CompFiveHigh.Ordinary at q
    unfold Raised
    tauto
  refine ⟨by decide,?_,?_⟩
  · intro c q
    rw [charge,if_neg (off c q)]
    split <;> decide +kernel
  intro c q e
  rw [charge,if_neg (off c q),if_neg e]

theorem raised (inv : Inv P) (act : Live b) (row : b%288=82) (up : Raised b)
    (s : Stock charge P b) : Q P b := by
  have prior : Stock price P b := by
    intro c l r lt
    apply s c l r
    rw [show charge b=2^448*price b from if_pos up]
    refine (Nat.mul_le_mul_right c (bound c)).trans_lt ?_
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos 448)
  have below := restrict act row (by decide +kernel : 0 < Row314OwnThreeFourFive.ceiling) prior
  obtain ⟨h,rfl⟩ : ∃ h, b=82+288*h := ⟨b/288,by omega⟩
  rcases up with a|a|a|a
  · exact Row314OwnThreeFourFive.ownThree_paid inv (by omega : h%8=5) below
  · exact Row314OwnThreeFourFive.ownFour_paid inv (by omega : h%16=1) below
  · exact Row314OwnThreeFourFive.ownFive_paid inv (by omega : h%32=9) below
  exact Row314OwnThreeFourFive.special_paid inv (by omega : h%32768=20871) below

theorem five (inv : Inv P) (act : Live b) (row : b%288=82) (off : ¬Raised b)
    (tag : b%2304=2098) (s : Stock charge P b) : Q P b := by
  have below := restrict act row (by decide : 0 < 1) s
  have large : 2^416*Row314CompFiveHigh.unit ≤ charge b := by
    rw [charge,if_neg off,if_pos tag]
    decide +kernel
  obtain ⟨h,rfl⟩ : ∃ h, b=82+288*h := ⟨b/288,by omega⟩
  exact Row314CompFiveHigh.compFive_paid tariff inv (by omega : h%8=7) act large below

theorem other (off : ¬Raised b) (no : b%2304≠2098) (skip : b%4608≠946) :
    fee b ≤ 2^416 := by
  classical
  by_cases one : b%576=82
  · exact (Row314TowerLog.cap one).trans (by decide +kernel)
  rw [fee,Row314TwoFamilyPrice.off_six grade skip,
    Row314FlexiblePrice.at_not_one grade one,Row314StratifiedPrice.at_noncomp5 grade no,
    Row314FootRank.price,if_neg off,if_neg skip,if_neg one]
  decide +kernel

theorem local_step (inv : Inv P) (pool : Pool P M) (act : Live b) (row : b%288=82)
    (fit : K*(charge b*b) < M) (s : Stock charge P b) : Q P b := by
  by_cases up : Raised b
  · exact raised inv act row up s
  by_cases tag : b%2304=2098
  · exact five inv act row up tag s
  have cash := (Nat.mul_le_mul_left K (Nat.mul_le_mul_right b (low b))).trans_lt fit
  by_cases six : b%4608=946
  · exact Row314LocalSix.six inv pool act six cash
  exact pool b (by omega) (by omega) ((Row314TowerZero.cap_live act row
    (other up tag six) (Nat.two_pow_pos _)).trans_lt cash)

theorem pay (inv : Inv P) (pool : Pool P M) (act : Live b) (row : b%288=82)
    (fit : K*(charge b*b) < M) : Q P b := by
  refine Row314Local314.iterate (M:=charge b*b+1) (f:=charge) ?_ act row (Nat.lt_succ_self _)
  intro c l r lt s
  exact local_step inv pool l r
    ((Nat.mul_le_mul_left K (Nat.le_of_lt_succ lt)).trans_lt fit) s

theorem supply (inv : Inv P) (pool : Pool P M) (fit : K*2^551*H ≤ M) :
    Supply P H := by
  intro c act row lt
  apply pay inv pool act row
  rw [Nat.mul_assoc K] at fit
  exact (Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_right _ (high c)).trans_lt
    (Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos _))) (show 0 < K from Nat.succ_pos _)).trans_le fit

#print axioms bound
#print axioms low
#print axioms high
#print axioms tariff
#print axioms raised
#print axioms five
#print axioms other
#print axioms local_step
#print axioms pay
#print axioms supply
end CollatzConjecture.Row314PhysicalTariff
