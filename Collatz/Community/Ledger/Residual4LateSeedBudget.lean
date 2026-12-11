import Collatz.Community.Ledger.OriginalElasticResidualUpperWitness

/-! The original price and clock impose an eighth-power constraint on
the transferred small-seed ancestor at a partial inverse cut. -/

namespace CollatzConjecture.Residual4LateSeedBudget

open Function
open private iterate_growth from Collatz.Community.Ledger.OriginalElasticResidualUpperWitness

theorem growth_fifths (s y : ℕ) :
    (shortcutStep^[s] y+1)^5 ≤ 2^(3*s)*(y+1)^5 := by
  have raw := Nat.pow_le_pow_left (iterate_growth s y) 5
  simp only [mul_pow, ←pow_mul] at raw
  have ratio : (3:ℕ)^(s*5) ≤ (2:ℕ)^(s*8) := by
    rw [Nat.mul_comm s 5,Nat.mul_comm s 8,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have cmp := raw.trans (Nat.mul_le_mul_right ((y+1)^5) ratio)
  have factor : (2:ℕ)^(s*8) = (2:ℕ)^(s*5)*2^(3*s) := by
    rw [←pow_add,show s*5+3*s=s*8 by omega]
  rw [factor,mul_assoc] at cmp
  exact Nat.le_of_mul_le_mul_left cmp (by positivity)

/-- The hypotheses are the two affine inequalities from transfer of the
inverse prefix, the remaining ordinary forward leg, and the original wallet. -/
theorem late_budget {K B U c x y z q m s J : ℕ}
    (physical : U*x ≤ c*z) (seed : 3^q*x ≤ 2^m*c)
    (finish : shortcutStep^[s] y = z) (clock : m+s ≤ J) (wallet : K*y ≤ B) :
    (K*U)^5*x^8*3^(3*q) ≤ c^8*(B+K)^5*2^(3*J) := by
  have growth := growth_fifths s y
  rw [finish] at growth
  have magnitude : (U*x)^5 ≤ c^5*(2^(3*s)*(y+1)^5) := by
    calc
      _ ≤ (c*z)^5 := Nat.pow_le_pow_left physical _
      _ ≤ (c*(z+1))^5 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _
      _ = c^5*(z+1)^5 := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ growth
  have with_price : (K*(U*x))^5 ≤ c^5*(K*(y+1))^5*2^(3*s) := by
    calc
      _ = K^5*(U*x)^5 := by rw [mul_pow]
      _ ≤ K^5*(c^5*(2^(3*s)*(y+1)^5)) := Nat.mul_le_mul_left _ magnitude
      _ = _ := by rw [mul_pow]; ring
  have remaining : (3^q*x)^3*2^(3*s) ≤ c^3*2^(3*J) := by
    calc
      _ ≤ (2^m*c)^3*2^(3*s) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left seed _)
      _ = c^3*2^(3*(m+s)) := by
        rw [mul_pow, ←pow_mul, show m*3=3*m by omega, mul_add, pow_add]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 3 clock))
  have fee : (K*(y+1))^5 ≤ (B+K)^5 := by
    apply Nat.pow_le_pow_left
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right wallet K
  calc
    _ = (K*(U*x))^5*(3^q*x)^3 := by
      simp only [mul_pow, ←pow_mul]
      rw [show q*3=3*q by omega]
      ring
    _ ≤ (c^5*(K*(y+1))^5*2^(3*s))*(3^q*x)^3 :=
      Nat.mul_le_mul_right _ with_price
    _ = (c^5*(K*(y+1))^5)*((3^q*x)^3*2^(3*s)) := by ring
    _ ≤ (c^5*(B+K)^5)*(c^3*2^(3*J)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ fee) remaining
    _ = _ := by ring

#print axioms growth_fifths
#print axioms late_budget

end CollatzConjecture.Residual4LateSeedBudget
