import Mathlib
import Collatz.Community.Ledger.MixedPredChainDeficit

/-! MixedPredChainExactCount (lean-a, 2026-12-18, lean-24739254771d).

Companion to landed MixedPredChainDeficit (8aae32a8, n-0b7974aa58):
strict deficit when a word contains `D`, exact maximal `O` and
`D + kO` counts as `v3` values, and landing quotient forms.
Consumer think-aec5281a36ad / a068 mixed-payback valuation target.
Below/Path existence not claimed. -/

namespace CollatzConjecture.MixedPredChainExactCount

open CollatzConjecture.MixedPredChainDeficit

theorem deficit_pos_of_not_noD (w : List Op) (hw : ¬ NoD w) :
    0 < deficit w := by
  have hnn := deficit_nonneg w
  have hne : deficit w ≠ 0 := by
    intro h
    exact hw ((deficit_eq_zero_iff w).mp h)
  exact lt_of_le_of_ne hnn (Ne.symm hne)

theorem applyWord_add_one_lt_of_not_noD (w : List Op) (hw : ¬ NoD w)
    (x : ℚ) : applyWord w x + 1 < alpha w * (x + 1) := by
  rw [applyWord_add_one]
  have := deficit_pos_of_not_noD w hw
  linarith

/-- Maximal feasible `O` count from `y` is exactly `v3(y + 1)`. -/
theorem feasibleO_exact_iff (k y : ℕ) :
    (FeasibleO k y ∧ ¬ FeasibleO (k + 1) y) ↔
      k = (y + 1).factorization 3 := by
  have hne : y + 1 ≠ 0 := by omega
  have hprime : Nat.Prime 3 := by norm_num
  have key : ∀ s : ℕ, FeasibleO s y ↔ s ≤ (y + 1).factorization 3 := by
    intro s
    rw [feasibleO_iff, hprime.pow_dvd_iff_le_factorization hne]
  rw [key k, key (k + 1)]
  omega

/-- Maximal feasible `D + kO` count from `x` is exactly `v3(2x + 1)`. -/
theorem d_then_o_exact_iff (k x : ℕ) :
    (FeasibleO k (2 * x) ∧ ¬ FeasibleO (k + 1) (2 * x)) ↔
      k = (2 * x + 1).factorization 3 := by
  have hne : 2 * x + 1 ≠ 0 := by omega
  have hprime : Nat.Prime 3 := by norm_num
  have key : ∀ s : ℕ, FeasibleO s (2 * x) ↔
      s ≤ (2 * x + 1).factorization 3 := by
    intro s
    rw [d_then_o_iff, hprime.pow_dvd_iff_le_factorization hne]
  rw [key k, key (k + 1)]
  omega

/-- Landing quotient: if `y + 1 = 3^k * q` then `oIter k y + 1 = 2^k * q`. -/
theorem oIter_landing_quotient (k y q : ℕ) (h : y + 1 = 3 ^ k * q) :
    oIter k (y : ℚ) + 1 = (2 : ℚ) ^ k * q := by
  rw [oIter_add_one]
  have hq : (y : ℚ) + 1 = (3 : ℚ) ^ k * q := by
    have := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast at this
    linarith
  rw [hq]
  field_simp
  rw [← mul_pow]
  norm_num [mul_comm]

/-- `D + kO` landing quotient: if `2x + 1 = 3^k * q` then the landing
value plus one is `2^k * q`. -/
theorem d_then_o_landing_quotient (k x q : ℕ) (h : 2 * x + 1 = 3 ^ k * q) :
    oIter k (2 * (x : ℚ)) + 1 = (2 : ℚ) ^ k * q := by
  rw [d_then_o_landing]
  have hq : 2 * (x : ℚ) + 1 = (3 : ℚ) ^ k * q := by
    have := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast at this
    linarith
  rw [hq]
  field_simp
  rw [← mul_pow]
  norm_num [mul_comm]

/-- `D + 2O` landing quotient: if `x + 5 = 9^r * q` then
`fIter r x + 5 = 8^r * q`. -/
theorem fIter_landing_quotient (r x q : ℕ) (h : x + 5 = 9 ^ r * q) :
    fIter r (x : ℚ) + 5 = (8 : ℚ) ^ r * q := by
  rw [fIter_add_five]
  have hq : (x : ℚ) + 5 = (9 : ℚ) ^ r * q := by
    have := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast at this
    linarith
  rw [hq]
  field_simp
  rw [← mul_pow]
  norm_num [mul_comm]

end CollatzConjecture.MixedPredChainExactCount
