import Mathlib.Tactic

namespace CollatzConjecture.OneFamilyCashVariableTariff

/-- Two more odds pay for every added half at the original wallet. -/
theorem wide_band {j H : ℕ} (enough : 36+2*H≤j) :
    8*196609*2^(j+H) < 3^j := by
  let r := j-(36+2*H)
  have eq : j=36+2*H+r := by dsimp [r]; omega
  have lhs : j+H=36+3*H+r := by omega
  have h₁ : 8*196609*(2:ℕ)^36 < (3:ℕ)^36 := by decide +kernel
  have h₂ : (2:ℕ)^(3*H) ≤ 3^(2*H) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) H
  have h₃ : (2:ℕ)^r ≤ 3^r := Nat.pow_le_pow_left (by decide) _
  calc
    8*196609*2^(j+H) = (8*196609*2^36)*2^(3*H)*2^r := by rw [lhs,pow_add,pow_add]; ring
    _ < 3^36*2^(3*H)*2^r :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h₁ (by positivity)) (by positivity)
    _ ≤ 3^36*3^(2*H)*3^r := Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) h₃
    _ = 3^j := by rw [eq,pow_add,pow_add]

#print axioms wide_band
end CollatzConjecture.OneFamilyCashVariableTariff
