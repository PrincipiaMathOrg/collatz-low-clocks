import Collatz.Community.Ledger.Row314TowerZero
import Collatz.Community.Ledger.Row314TowerLog

namespace CollatzConjecture.Row314SignedClock
open Row314PositiveFloor (Pool)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (parent)
open ThreeRow224Price (Live)
open Row314TowerZero (cap_live zero_line)
open Row314DyadicAnchor (align)
open ThreeLowPairRank (Q)
set_option maxRecDepth 85000
set_option maxHeartbeats 39000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R c w i j k : ℕ}

theorem cap (one : c%576=82) : old c ≤ K*(2^352*c) := by
  have live : Live c := by
    obtain ⟨h,eq,ev⟩ : ∃ h, c=parent h ∧ h%2=0 := ⟨c/288,by unfold parent; omega,by omega⟩
    rw [eq]
    exact Row314OwnOneTwinVariableClock.own1_live ev
  exact cap_live live (by omega) (Row314TowerLog.cap one) (Nat.two_pow_pos _)

theorem cost (one : c%576=82) (small : c<2*(2^k*w))
    (reserve : K*(2^353*(2^k*w)) ≤ R) : old c<R := by
  apply (cap one).trans_lt
  apply lt_of_lt_of_le _ reserve
  rw [show 2^353*(2^k*w)=2^352*(2*(2^k*w)) by rw [pow_succ 2 352,Nat.mul_assoc]]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left small
    (Nat.two_pow_pos _)) (show 0<K from Nat.succ_pos _)

/-- One adaptive height-one comparison, affordable uniformly over ternary units. -/
theorem choose (u : w%3≠0) (fit : K*(2^645*w) ≤ R) :
    ∃ k n, 131 ≤ k ∧ k ≤ 292 ∧ 2^k*w=70+486*n ∧
      old (82+576*n)<R ∧ K*(2^353*(2^k*w)) ≤ R := by
  obtain ⟨i,lo,hi,-,phase⟩ := Row314TowerLog.pick_both w u
  let k := i+47
  have a : 131 ≤ k := by unfold k;omega
  have b : k ≤ 292 := by unfold k;omega
  have res : (2^k*w)%243=70 := phase
  have even : 2 ∣ 2^k*w := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k≠0)) _
  obtain ⟨n,e⟩ : ∃ n, 2^k*w=70+486*n := ⟨(2^k*w)/486,by omega⟩
  have room : K*(2^353*(2^k*w)) ≤ R := by
    refine le_trans ?_ fit
    rw [←Nat.mul_assoc (2^353),←pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨k,n,a,b,e,cost (by omega) (by omega) room,room⟩

/-- A second direction out of a unit. Here the lower arm is an exact power
of two times w, and the upper arm joins the same negative family as at 70. -/
theorem zero_contact (inv : Inv P) (pool : Pool P R) (phase : (2^k*w)%729=107)
    (reserve : K*(2^353*(2^k*w)) ≤ R) :
    P w ↔ P (9*(2^k*w)-28) := by
  obtain ⟨n,e⟩ : ∃ n, 2^k*w=107+729*n := ⟨(2^k*w)/729,by omega⟩
  have pay : old (82+576*n)<R := cost (by omega) (by omega) reserve
  have ok : Q P (82+576*n) := pool _ (by omega) (by omega) pay
  have h := align inv ⟨82,576⟩ ⟨107,729⟩ ⟨935,6561⟩ 6 6 0 0 n (by decide +kernel) ok
  change P (107+729*n) ↔ P (935+6561*n) at h
  rw [←e,← show 9*(2^k*w)-28=935+6561*n by omega] at h
  exact (zero_line inv k w).symm.trans h

#print axioms cap
#print axioms cost
#print axioms choose
#print axioms zero_contact
end CollatzConjecture.Row314SignedClock
