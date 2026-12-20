import Collatz.Ledger.CycleFormula

/-! Constant words have a root independent of the number of repetitions. -/

namespace CollatzConjecture.CycleConstant

theorem denominator_factor (a k : ℕ) :
    cycleDenominator (List.replicate k a) =
      (wordNumerator (List.replicate k a) : ℤ) * (2 ^ a - 3) := by
  unfold cycleDenominator
  induction k with
  | zero => simp [wordNumerator]
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, List.length_cons, wordNumerator,
        pow_add, pow_succ]
    push_cast
    linear_combination (2 : ℤ) ^ a * ih

theorem root (a k : ℕ) (hk : 0 < k) :
    cycleRoot (List.replicate k a) = 1 / ((2 : ℚ) ^ a - 3) := by
  have hw : List.replicate k a ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp at hl
    omega
  have hn : (wordNumerator (List.replicate k a) : ℚ) ≠ 0 := by
    exact_mod_cast (wordNumerator_pos hw).ne'
  rw [cycleRoot, denominator_factor]
  push_cast
  simpa only [mul_one] using mul_div_mul_left (1 : ℚ) ((2 : ℚ) ^ a - 3) hn

theorem twos (k : ℕ) (hk : 0 < k) :
    cycleRoot (List.replicate k 2) = 1 := by
  rw [root 2 k hk]
  norm_num

theorem ones (k : ℕ) (hk : 0 < k) :
    cycleRoot (List.replicate k 1) = -1 := by
  rw [root 1 k hk]
  norm_num

theorem twos_numerator (k : ℕ) :
    (wordNumerator (List.replicate k 2) : ℤ) = cycleDenominator (List.replicate k 2) := by
  rw [denominator_factor]
  norm_num

#print axioms denominator_factor
#print axioms root
#print axioms twos
#print axioms ones
#print axioms twos_numerator

end CollatzConjecture.CycleConstant
