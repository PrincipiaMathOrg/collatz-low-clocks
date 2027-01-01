import Collatz.Community.Ledger.PureExitSandwich
import Collatz.Community.Ledger.EvenCoverActualParent

namespace CollatzConjecture.PureOriginalUpperClockFloor
open Function MixedBundleTrajectory PureExitOdds EvenCoverActualParent
open PureExitSandwich (U)
open private lowPow parent_bounds from Collatz.Community.Ledger.PureExitSandwich

private theorem geometry (k r : ℕ) (large : 73 ≤ k) :
    728*3^(7*k+odds r (U k)) ≤ 2^r*shortcutStep^[r] (U k) := by
  have power : (17:ℕ) ≤ 3^(7*k) :=
    (show (17:ℕ)≤3^3 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have first : 728*3^(7*k) ≤ U k := by
    unfold U
    rw [pow_add]
    change 728*3^(7*k) ≤ 3^(7*k)*729-17
    omega
  rw [pow_add, ← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ first).trans
    ((Nat.mul_comm (U k) (3^odds r (U k))).le.trans (lower r (U k)))

/-- A uniform post-exit lower bound for the original full-tariff receipt. -/
theorem unaffordable (k r : ℕ) (large : 73 ≤ k)
    (budget : 665*r ≤ 63*k+1054*odds r (U k)+665*101) :
    81000*B k 1 < cost*shortcutStep^[r] (U k) := by
  let o := odds r (U k)
  let y := shortcutStep^[r] (U k)
  have exponent := lowPow k o r 101 budget
  rw [pow_add 2] at exponent
  have price : 81000*512*2^101 < cost*728 := by decide +kernel
  have positive : 0 < (3:ℕ)^(7*k+o) := by positivity
  have comparison : (81000*B k 1)*2^r < (cost*y)*2^r := calc
    _ ≤ (81000*(512*2^(11*k)))*2^r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (parent_bounds k).2)
    _ = 81000*512*(2^(11*k)*2^r) := by ring
    _ ≤ 81000*512*(2^101*3^(7*k+o)) := Nat.mul_le_mul_left _ exponent
    _ < cost*728*3^(7*k+o) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right price positive
    _ ≤ cost*(2^r*y) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (geometry k r large)
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right comparison

theorem clockFloor (k r : ℕ) (large : 73 ≤ k)
    (paid : cost*shortcutStep^[r] (U k) ≤ 81000*B k 1) :
    102+(63*k+1054*odds r (U k))/665 ≤ r := by
  have bound : ¬665*r ≤ 63*k+1054*odds r (U k)+665*101 := by
    intro h
    exact (not_lt_of_ge paid) (unaffordable k r large h)
  omega

#print axioms unaffordable
#print axioms clockFloor
end CollatzConjecture.PureOriginalUpperClockFloor
