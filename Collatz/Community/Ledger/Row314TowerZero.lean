import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.OneFamilyRetainedSource

namespace CollatzConjecture.Row314TowerZero
open Row314PositiveFloor (Pool)
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (parent)
open Row314CostedPointed (K)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314TwoFamilyIndependentPointed (fee)
open Row314OwnOneFullGradeTable (grade)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form value)
open Row314DyadicAnchor (align)
open private stock Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 53000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {M w c i : ℕ}

theorem zero_line (inv : Inv P) (i w : ℕ) : P (2^i*w) ↔ P w := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Nat.mul_assoc]
    have h := inv (2*(2^i*w))
    rw [OneFamilyRetainedSource.step_eq,if_pos (by omega),
      show 2*(2^i*w)/2=2^i*w by omega] at h
    exact h.trans ih

theorem minus_line (inv : Inv P) (i w : ℕ) (pos : 0 < w) :
    P (2^i*w-1) ↔ P (3^i*w-1) := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',Nat.mul_assoc]
    have real : 0 < 2^i*w := Nat.mul_pos (Nat.two_pow_pos _) pos
    have h := inv (2*(2^i*w)-1)
    rw [OneFamilyRetainedSource.step_odd (by omega),
      show (3*(2*(2^i*w)-1)+1)/2=3*(2^i*w)-1 by omega,
      Nat.mul_left_comm 3] at h
    have e := h.trans (ih (3*w) (by omega))
    rw [pow_succ,Nat.mul_assoc]
    exact e

theorem cap_live {r : ℕ} (live : Live c) (row : c%288=82)
    (bound : fee c ≤ r) (rp : 0 < r) : old c ≤ K*(r*c) := by
  classical
  by_cases hit : Discounted c
  · rw [show old c=c from Row314CostlyTerminalLift.at_discount hit]
    exact (Nat.le_mul_of_pos_left c rp).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have eq : stock c=fee c*c := ThreeRow314Price.at_open314 live row
  rw [show old c=K*stock c from Row314CostlyTerminalLift.at_retained hit,eq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)

theorem cap_one (one : c%576=82) : old c ≤ K*(2^576*c) := by
  have live : Live c := by
    obtain ⟨h,eq,ev⟩ : ∃ h, c=parent h ∧ h%2=0 := ⟨c/288,by unfold parent; omega,by omega⟩
    rw [eq]
    exact Row314OwnOneTwinVariableClock.own1_live ev
  refine cap_live live (by omega) ?_ (by decide)
  rw [fee,Row314TwoFamilyPrice.off_six grade (by omega)]
  refine (Row314FlexiblePrice.own_cap grade one).trans ?_
  unfold Row314FootRank.factor
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.min_le_left 15 (grade (Row314FootRank.idx c))
  omega

theorem cap_six (n : ℕ) : old (946+9216*n) ≤ K*(2^600*(946+9216*n)) := by
  classical
  have live : Live (946+9216*n) := by
    refine ⟨Or.inr (Or.inr ⟨3+32*n,by omega,?_⟩),Or.inr (by omega)⟩
    rintro (a|a|⟨g,w,e,-⟩)
    · omega
    · omega
    · have dv : 4^5 ∣ 4^(g+11)*w := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 4 (by omega)) _
      omega
  refine cap_live live (by omega) ?_ (by decide)
  unfold fee
  by_cases six : CheapSix (946+9216*n)
  · rw [Row314TwoFamilyPrice.low_six grade (by omega) six]
    decide
  rw [Row314TwoFamilyPrice.high_six grade (by omega) six]
  exact le_rfl

/-- A live companion six reads as a comparison at 50 mod 486 after nine steps. -/
theorem reduced (inv : Inv P) (pool : Pool P M) (n : ℕ)
    (fit : K*(2^600*(946+9216*n)) < M) : Q P (50+486*n) := by
  have ok : Q P (946+9216*n) := pool _ (by omega) (by omega) ((cap_six n).trans_lt fit)
  have g := align inv ⟨946,9216⟩ ⟨50,486⟩ ⟨449,4374⟩ 9 9 0 0 n (by decide +kernel) ok
  change P (50+486*n) ↔ P (449+4374*n) at g
  unfold Q
  rw [show 9*(50+486*n)-1=449+4374*n by omega]
  exact g

theorem lift_zero (inv : Inv P) (pool : Pool P M) (wp : 0 < w)
    (ip : 1 ≤ i) (res : (2^i*w)%243=50)
    (fit : K*(2^600*(32*(2^i*w))) ≤ M) :
    P w ↔ P (3^(i+2)*w-1) := by
  have even : 2 ∣ 2^i*w := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : i≠0)) _
  obtain ⟨n,eq⟩ : ∃ n, 2^i*w=50+486*n := ⟨(2^i*w)/486,by omega⟩
  have small : K*(2^600*(946+9216*n)) < M :=
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (show 946+9216*n < 32*(2^i*w) by omega) (Nat.two_pow_pos 600))
      (show 0 < K from Nat.succ_pos _)).trans_le fit
  have a := reduced inv pool n small
  rw [← eq] at a
  unfold Q at a
  rw [Nat.mul_left_comm 9] at a
  have endpt := (zero_line inv i w).symm.trans (a.trans (minus_line inv i (9*w) (by omega)))
  rw [pow_add,Nat.mul_assoc]
  exact endpt

#print axioms zero_line
#print axioms minus_line
#print axioms cap_live
#print axioms cap_one
#print axioms cap_six
#print axioms reduced
#print axioms lift_zero
end CollatzConjecture.Row314TowerZero
