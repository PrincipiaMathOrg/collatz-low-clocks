import Collatz.Community.Ledger.Row314TowerZero
import Collatz.Community.Ledger.Row314TowerLog
import Collatz.Community.Ledger.Row314MinusSpan

namespace CollatzConjecture.Row314NegativeUnit
open Row314PositiveFloor (Pool)
open Row314CriticalOriginal (L)
open Row314CostedPointed (K)
open Row314CriticalTransfer (Inv)
open Row314TowerZero (zero_line minus_line lift_zero)
open Row314MinusSpan (descend long)
open ThreeLowPairRank (Q)
set_option maxRecDepth 80000
set_option maxHeartbeats 41000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R w i j : ℕ}

/-- Collapse an entire range of negative phases to one common representative
of the unit itself. The price is independent of its residue. -/
theorem anchor (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3 ≠ 0)
    (fit : K*(2^850*w) ≤ R) : P w ↔ P (2^86*w-1) := by
  obtain ⟨i,lo,hi,res,-⟩ := Row314TowerLog.pick_both w u
  have room : K*(2^600*(32*(2^i*w))) ≤ R := by
    apply le_trans _ fit
    refine Nat.mul_le_mul_left _ ?_
    have eq : 2^600*(32*(2^i*w))=2^(605+i)*w := by
      rw [pow_add];ring
    rw [eq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have later : K*(2^68*(2^(i+2)*w)) ≤ R := by
    apply le_trans _ fit
    refine Nat.mul_le_mul_left _ ?_
    rw [←Nat.mul_assoc,←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have first := lift_zero inv pool wp (by omega : 1 ≤ i) res room
  exact (first.trans (minus_line inv (i+2) w wp).symm).trans
    (descend inv pool wp (by omega : 86 ≤ i+2) later)

theorem paired (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3 ≠ 0)
    (reserve : K*(2^850*w) ≤ R) (lo : 86 ≤ i) (wallet : K*(2^68*(2^i*w)) ≤ R) :
    (P (2^i*w-1) ↔ P w) ∧ (P (3^i*w-1) ↔ P w) := by
  have h := (descend inv pool wp lo wallet).trans (anchor inv pool wp u reserve).symm
  exact ⟨h,(minus_line inv i w wp).symm.trans h⟩

theorem deep (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3 ≠ 0)
    (reserve : K*(2^850*w) ≤ R) (lo : 116 ≤ i) (wallet : L*(36864*(2^i*w)) ≤ R) :
    P (2^i*w-1) ↔ P w :=
  (long inv pool wp lo wallet).trans (anchor inv pool wp u reserve).symm

theorem dyadic (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3 ≠ 0)
    (lo : 803 ≤ j) (wallet : L*(147456*(2^j*w)) ≤ R) : Q P (2^j*w) := by
  have reserve : K*(2^850*w) ≤ R := by
    refine le_trans ?_ wallet
    have base : K*2^850 ≤ L*147456*2^803 := by decide +kernel
    have step := base.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lo))
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right w step
  have cash : L*(36864*(2^(j+2)*w)) ≤ R := by
    have e : 36864*(2^(j+2)*w)=147456*(2^j*w) := by rw [pow_add];ring
    rw [e];exact wallet
  have a := deep inv pool wp u reserve (show 116 ≤ j+2 by omega) cash
  have b := minus_line inv 2 (2^j*w) (by positivity)
  rw [←Nat.mul_assoc,←pow_add,Nat.add_comm 2 j] at b
  exact (zero_line inv j w).trans (a.symm.trans b)

#print axioms anchor
#print axioms paired
#print axioms deep
#print axioms dyadic
end CollatzConjecture.Row314NegativeUnit
