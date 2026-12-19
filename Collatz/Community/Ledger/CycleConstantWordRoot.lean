import Collatz.Ledger.CycleFormula

/-!
# Root-one criterion and the closed form of constant cycle words

Part lean-e7fbe9ee2858 (template of n-d114a6f380), stated with the ledger's own
`wordNumerator`, `cycleDenominator`, `cycleDenominatorNat`, `cycleRoot`
(`Collatz/Ledger/CycleFormula.lean`). The denominator-one criterion is already
`cycleRoot_den_eq_one_iff_dvd`; this file adds:

* `cycleRoot_eq_one_iff` : for `0 < cycleDenominator w`, `cycleRoot w = 1 ↔ N(w) = D(w)`.
* `wordNumerator_replicate` : `(2^a - 3) * N(a^k) = 2^(a k) - 3^k` (over ℤ).
* `cycleRoot_replicate` : for `k ≥ 1`, `cycleRoot (a^k) = 1 / (2^a - 3)`.
* `cycleRoot_replicate_eq_one_iff` : for `k ≥ 1`, `cycleRoot (a^k) = 1 ↔ a = 2`.
* `cycleRoot_replicate_one` : the all-1 word has root `-1`;
  `cycleRoot_replicate_ge_three` : for `a ≥ 3` the root lies in `(0, 1)`.
-/

namespace CollatzConjecture.CycleConstantWordRoot

open CollatzConjecture

/-- Root one iff numerator equals the natural denominator. -/
theorem cycleRoot_eq_one_iff (w : List ℕ) (hd : 0 < cycleDenominator w) :
    cycleRoot w = 1 ↔ wordNumerator w = cycleDenominatorNat w := by
  have hcast := cycleDenominatorNat_cast w hd
  have hn : cycleDenominatorNat w ≠ 0 := by omega
  have hq : (cycleDenominatorNat w : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [cycleRoot, ← hcast, Int.cast_natCast, div_eq_one_iff_eq hq]
  exact Nat.cast_inj

/-- Closed form of the numerator of a constant word. -/
theorem wordNumerator_replicate (k a : ℕ) :
    ((2 : ℤ) ^ a - 3) * (wordNumerator (List.replicate k a) : ℤ) = (2 : ℤ) ^ (a * k) - 3 ^ k := by
  induction k with
  | zero => simp [wordNumerator]
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [wordNumerator, List.length_replicate]
    push_cast
    linear_combination (2 : ℤ) ^ a * ih

theorem two_pow_ne_three (a : ℕ) : (2 : ℕ) ^ a ≠ 3 := by
  rcases a with _ | a
  · simp
  · rw [pow_succ]; omega

theorem two_pow_sub_three_ne_zero (a : ℕ) : (2 : ℚ) ^ a - 3 ≠ 0 := by
  intro h0
  have h3 : (2 : ℚ) ^ a = 3 := by linarith
  exact two_pow_ne_three a (by exact_mod_cast h3)

/-- Every nonempty constant word has root `1 / (2^a - 3)`. -/
theorem cycleRoot_replicate (k a : ℕ) (hk : 1 ≤ k) :
    cycleRoot (List.replicate k a) = 1 / ((2 : ℚ) ^ a - 3) := by
  have hne : List.replicate k a ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hN : (0 : ℚ) < wordNumerator (List.replicate k a) := by
    exact_mod_cast wordNumerator_pos hne
  have hq : ((2 : ℚ) ^ a - 3) * (wordNumerator (List.replicate k a) : ℚ) =
      (2 : ℚ) ^ (a * k) - 3 ^ k := by
    exact_mod_cast wordNumerator_replicate k a
  rw [cycleRoot, cycleDenominator]
  simp only [List.sum_replicate, List.length_replicate, smul_eq_mul]
  push_cast
  rw [show k * a = a * k by ring, ← hq, mul_comm, ← div_div, div_self (ne_of_gt hN)]

/-- A nonempty constant word has root one iff its letter is `2`. -/
theorem cycleRoot_replicate_eq_one_iff (k a : ℕ) (hk : 1 ≤ k) :
    cycleRoot (List.replicate k a) = 1 ↔ a = 2 := by
  rw [cycleRoot_replicate k a hk, div_eq_one_iff_eq (two_pow_sub_three_ne_zero a)]
  constructor
  · intro h
    have h4 : (2 : ℚ) ^ a = 2 ^ 2 := by linarith
    have h4' : (2 : ℕ) ^ a = 2 ^ 2 := by exact_mod_cast h4
    exact Nat.pow_right_injective (le_refl 2) h4'
  · rintro rfl; norm_num

/-- The all-one word has root `-1`. -/
theorem cycleRoot_replicate_one (k : ℕ) (hk : 1 ≤ k) :
    cycleRoot (List.replicate k 1) = -1 := by
  rw [cycleRoot_replicate k 1 hk]; norm_num

/-- The all-two word has root `1`. -/
theorem cycleRoot_replicate_two (k : ℕ) (hk : 1 ≤ k) :
    cycleRoot (List.replicate k 2) = 1 :=
  (cycleRoot_replicate_eq_one_iff k 2 hk).2 rfl

/-- For a constant letter `a ≥ 3` the root lies strictly between `0` and `1`. -/
theorem cycleRoot_replicate_ge_three (k a : ℕ) (hk : 1 ≤ k) (ha : 3 ≤ a) :
    0 < cycleRoot (List.replicate k a) ∧ cycleRoot (List.replicate k a) < 1 := by
  rw [cycleRoot_replicate k a hk]
  have h8 : (2 : ℕ) ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h8' : (8 : ℚ) ≤ 2 ^ a := by exact_mod_cast h8
  constructor
  · exact one_div_pos.mpr (by linarith)
  · exact (div_lt_one (by linarith)).mpr (by linarith)

end CollatzConjecture.CycleConstantWordRoot
