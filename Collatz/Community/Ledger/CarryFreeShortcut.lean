import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.CarryFreeShortcut

open Function

private theorem shortcutStep_eq (n : Nat) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  simp only [shortcutStep, Nat.even_iff]

/-- The binary digit encoding of the shortcut on polynomials over `𝔽₂`. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else ((n ^^^ (2 * n)) - 1) / 2

private theorem add_eq_xor_add_twice_and (a b : Nat) :
    a + b = (a ^^^ b) + 2 * (a &&& b) := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    obtain rfl | hpos := Nat.eq_zero_or_pos b
    · simp
    have halves := ih hpos (a := a / 2)
    have xorParts := Nat.mod_add_div (a ^^^ b) 2
    have andParts := Nat.mod_add_div (a &&& b) 2
    have xorLow : (a ^^^ b) % 2 = a % 2 ^^^ b % 2 :=
      Nat.xor_mod_two_pow (n := 1)
    rw [xorLow, Nat.xor_div_two] at xorParts
    have andLow : (a &&& b) % 2 = a % 2 &&& b % 2 :=
      Nat.and_mod_two_pow (n := 1)
    rw [andLow, Nat.and_div_two] at andParts
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp [ha, hb] at xorParts andParts <;> omega

/-- On an odd input, the integer shortcut adds the exact carry defect. -/
theorem odd_step_eq (n : Nat) (odd : n % 2 = 1) :
    shortcutStep n = step n + (n &&& (2 * n)) + 1 := by
  have xorOdd : (n ^^^ (2 * n)) % 2 = 1 :=
    Nat.xor_mod_two_eq_one.mpr (by omega)
  have add := add_eq_xor_add_twice_and n (2 * n)
  rw [shortcutStep_eq, ite_eq_right (by omega), step, ite_eq_right (by omega)]
  omega

/-- The least significant output bits already differ at the first odd input. -/
theorem odd_step_mod_two_ne (n : Nat) (odd : n % 2 = 1) :
    shortcutStep n % 2 ≠ step n % 2 := by
  have andEven : (n &&& (2 * n)) % 2 = 0 := by
    have bits := Nat.and_mod_two_pow (a := n) (b := 2 * n) (n := 1)
    rw [Nat.pow_one, show (2 * n) % 2 = 0 by omega, Nat.and_zero] at bits
    exact bits
  rw [odd_step_eq n odd]
  omega

/-- Both shortcuts remove the same initial powers of two. -/
theorem iterate_on_two_pow_mul (n k : Nat) :
    (shortcutStep^[k]) (2^k * n) = n ∧ (step^[k]) (2^k * n) = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have form : 2^(k + 1) * n = 2 * (2^k * n) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    have even : (2 * (2^k * n)) % 2 = 0 := by omega
    have divide : (2 * (2^k * n)) / 2 = 2^k * n := by omega
    have integerStep : shortcutStep (2 * (2^k * n)) = 2^k * n := by
      rw [shortcutStep_eq, ite_eq_left even, divide]
    have polynomialStep : step (2 * (2^k * n)) = 2^k * n := by
      rw [step, ite_eq_left even, divide]
    rw [form, iterate_succ_apply, iterate_succ_apply, integerStep, polynomialStep]
    exact ih

/-- After the shared halving prefix, the first odd step splits the parity words. -/
theorem first_odd_output_mod_two_ne (n k : Nat) (odd : n % 2 = 1) :
    (shortcutStep^[k + 1]) (2^k * n) % 2 ≠ (step^[k + 1]) (2^k * n) % 2 := by
  obtain ⟨integerPrefix, polynomialPrefix⟩ := iterate_on_two_pow_mul n k
  rw [iterate_succ_apply', iterate_succ_apply', integerPrefix, polynomialPrefix]
  exact odd_step_mod_two_ne n odd

#print axioms odd_step_eq
#print axioms odd_step_mod_two_ne
#print axioms iterate_on_two_pow_mul
#print axioms first_odd_output_mod_two_ne

end CollatzConjecture.CarryFreeShortcut
