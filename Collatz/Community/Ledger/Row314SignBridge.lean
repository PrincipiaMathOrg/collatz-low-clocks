import Collatz.Community.Ledger.Row314SignStart
import Collatz.Community.Ledger.Row314SignedClock
import Collatz.Community.Ledger.Row314MinusSpan

namespace CollatzConjecture.Row314SignBridge
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (L)
open Row314CostedPointed (K)
open Row314PositiveFloor (Pool descend)
open Row314TowerZero (minus_line)
open Row314SignStart (positive flip cross_low)
set_option maxHeartbeats 50000000
set_option maxRecDepth 85000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R w j k i : ℕ}

theorem joined (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3 ≠ 0)
    (reserve : K*(2^645*w) ≤ R) : P (1+3^65*w) ↔ P (2^86*w-1) := by
  obtain ⟨k,n,a,b,e,price,cash⟩ := Row314SignedClock.choose u reserve
  have early : L*(2^(k+1)*w) ≤ R := by
    rw [pow_succ',Nat.mul_assoc 2]
    apply le_trans _ cash
    rw [←Nat.mul_assoc L,←Nat.mul_assoc K]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have mid : L*(8*(2^k*w)) ≤ R := by
    apply le_trans _ cash
    rw [←Nat.mul_assoc L,←Nat.mul_assoc K]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  have late : K*(2^68*(2^(k-31)*w)) ≤ R := by
    apply le_trans _ cash
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (by decide +kernel : 2^68 ≤ 2^353)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))
  exact (positive inv pool wp (by omega : 130 ≤ k) early).symm.trans
    ((flip inv pool wp (by omega : 88 ≤ k) mid e price).trans
      (Row314MinusSpan.descend inv pool wp (by omega : 86 ≤ k-31) late))

/-- Removing a common factor of three from the multiplier consumes
one of the positive and one of the negative phase transitions. -/
theorem uniform (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (reserve : K*(2^645*w) ≤ R) : P (1+3^65*w) ↔ P (2^86*w-1) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases u : w%3 ≠ 0
    · exact joined inv pool wp u reserve
    obtain ⟨v,rfl⟩ : ∃ v, w=3*v := ⟨w/3,by omega⟩
    have vp : 0 < v := by omega
    have l : K*(2^645*v) ≤ R :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (show v ≤ 3*v by omega))).trans reserve
    have p : L*(3^66*v) ≤ R := by
      apply le_trans _ l
      rw [←Nat.mul_assoc L,←Nat.mul_assoc K]
      exact Nat.mul_le_mul_right _ (by decide +kernel)
    have q : K*(2^68*(2^87*v)) ≤ R := by
      apply le_trans _ l
      rw [←Nat.mul_assoc (2^68),←Nat.mul_assoc K (2^68*2^87),←Nat.mul_assoc K (2^645)]
      exact Nat.mul_le_mul_right _ (by decide +kernel)
    have left := (descend inv pool vp (by decide : 65 ≤ 66) p).1
    have right := (minus_line inv 86 (3*v) (by omega)).trans
      (show P (3^86*(3*v)-1) ↔ P (2^86*v-1) by
        rw [←Nat.mul_assoc,←pow_succ]
        exact (minus_line inv 87 v vp).symm.trans
          (Row314MinusSpan.descend inv pool vp (by decide : 86 ≤ 87) q))
    rw [←Nat.mul_assoc (3^65),←pow_succ]
    exact left.trans ((ih v (by omega) vp l).trans right.symm)

theorem pair (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (reserve : K*(2^645*w) ≤ R) (lo : 65 ≤ i) (hi : 86 ≤ j)
    (pos : L*(3^i*w) ≤ R) (neg : K*(2^68*(2^j*w)) ≤ R) :
    P (1+3^i*w) ↔ P (3^j*w-1) :=
  (descend inv pool wp lo pos).1.trans ((uniform inv pool wp reserve).trans
    ((Row314MinusSpan.descend inv pool wp hi neg).symm.trans (minus_line inv j w wp)))

theorem binary (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (reserve : K*(2^645*w) ≤ R) (lo : 130 ≤ i) (hi : 116 ≤ j)
    (pos : L*(2^(i+1)*w) ≤ R) (neg : L*(36864*(2^j*w)) ≤ R) :
    P (1+2^i*w) ↔ P (2^j*w-1) :=
  (positive inv pool wp lo pos).trans ((uniform inv pool wp reserve).trans
    (Row314MinusSpan.long inv pool wp hi neg).symm)

#print axioms joined
#print axioms uniform
#print axioms pair
#print axioms binary
end CollatzConjecture.Row314SignBridge
