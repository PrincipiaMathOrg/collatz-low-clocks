import Mathlib.Tactic

namespace CollatzConjecture.TernaryDyadicInvariance

private theorem two_pow_add_two_mod_three (a : ℕ) :
    2 ^ (a + 2) % 3 = 2 ^ a % 3 := by
  rw [pow_add, Nat.mul_mod]
  norm_num

/-- Dyadic refinement preserves ternary residue obstruction:
refining a dyadic class by two bits, `x ↦ x + 2^(a+2)`, does
not change the residue mod `3` relative to the one-bit
refinement `x + 2^a`, since `2^(a+2) ≡ 2^a (mod 3)`.  Hence a
ternary obstruction present at depth `a` persists at every
even refinement depth. -/
theorem ternary_residue_dyadic_refinement (x a : ℕ) :
    (x + 2 ^ (a + 2)) % 3 = (x + 2 ^ a) % 3 := by
  have h := two_pow_add_two_mod_three a
  have hx : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  omega

theorem three_dvd_dyadic_refinement (x a : ℕ) :
    3 ∣ x + 2 ^ (a + 2) ↔ 3 ∣ x + 2 ^ a := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    ternary_residue_dyadic_refinement]

/-- One-bit refinement flips the ternary residue deterministically:
`2^(a+1) ≡ -2^a (mod 3)`, so the two children of a dyadic class
have distinct residues mod `3` whenever `3 ∤ 2^a` (always). -/
theorem ternary_residue_dyadic_children_ne (x a : ℕ) :
    (x + 2 ^ (a + 1)) % 3 ≠ (x + 2 ^ a) % 3 := by
  have h : 2 ^ a % 3 = 1 ∨ 2 ^ a % 3 = 2 := by
    induction a with
    | zero => left; norm_num
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> norm_num
  have h1 : 2 ^ (a + 1) % 3 = 2 ∨ 2 ^ (a + 1) % 3 = 1 := by
    rw [pow_succ, Nat.mul_mod]
    rcases h with h | h <;> rw [h] <;> norm_num
  have hx : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rcases h with h | h <;> rcases h1 with h1 | h1 <;> omega

end CollatzConjecture.TernaryDyadicInvariance
