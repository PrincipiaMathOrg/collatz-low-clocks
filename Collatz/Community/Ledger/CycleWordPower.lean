import Collatz.Ledger.CycleFormula

/-!
# Repeated cycle words have the same root

For a word `u` and `k ≥ 1`, the `k`-fold repetition `u ++ u ++ … ++ u` has the same cycle root
as `u` (with `A = 2^{Σu}`, `B = 3^{|u|}`: `N(u^k)·(A - B) = N(u)·(A^k - B^k)`).
So the Cycle Arithmetic open step only matters for words that are not proper powers.
-/

namespace CollatzConjecture.CycleWordPower

/-- `rep u k` is `u` repeated `k` times. -/
def rep (u : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => u ++ rep u k

theorem rep_length (u : List ℕ) (k : ℕ) : (rep u k).length = k * u.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih => simp [rep, ih]; ring

theorem rep_sum (u : List ℕ) (k : ℕ) : (rep u k).sum = k * u.sum := by
  induction k with
  | zero => simp [rep]
  | succ k ih => simp [rep, ih]; ring

theorem numerator_identity (u : List ℕ) (k : ℕ) :
    (wordNumerator (rep u k) : ℚ) * ((2 : ℚ) ^ u.sum - 3 ^ u.length) =
      (wordNumerator u : ℚ) * (((2 : ℚ) ^ u.sum) ^ k - ((3 : ℚ) ^ u.length) ^ k) := by
  induction k with
  | zero => simp [rep, wordNumerator]
  | succ k ih =>
    have h : (wordNumerator (u ++ rep u k) : ℚ) =
        (3 : ℚ) ^ (rep u k).length * wordNumerator u + (2 : ℚ) ^ u.sum * wordNumerator (rep u k) := by
      exact_mod_cast wordNumerator_append u (rep u k)
    rw [rep, h, rep_length, mul_comm k u.length, pow_mul]
    linear_combination (2 : ℚ) ^ u.sum * ih

theorem cycleRoot_rep (u : List ℕ) {k : ℕ} (hk : 0 < k) :
    cycleRoot (rep u k) = cycleRoot u := by
  unfold cycleRoot
  have hD : (cycleDenominator (rep u k) : ℚ) =
      ((2 : ℚ) ^ u.sum) ^ k - ((3 : ℚ) ^ u.length) ^ k := by
    simp only [cycleDenominator, rep_length, rep_sum]
    push_cast
    rw [mul_comm k u.sum, mul_comm k u.length, pow_mul, pow_mul]
  have hD1 : (cycleDenominator u : ℚ) = (2 : ℚ) ^ u.sum - 3 ^ u.length := by
    simp [cycleDenominator]
  rw [hD, hD1]
  by_cases h0 : (2 : ℚ) ^ u.sum - 3 ^ u.length = 0
  · have hAB : (2 : ℚ) ^ u.sum = 3 ^ u.length := by linarith
    rw [h0, hAB, sub_self, div_zero, div_zero]
  · have hk0 : ((2 : ℚ) ^ u.sum) ^ k - ((3 : ℚ) ^ u.length) ^ k ≠ 0 := by
      intro h
      apply h0
      have := (pow_left_inj₀ (by positivity) (by positivity) hk.ne').mp (sub_eq_zero.mp h)
      rw [this, sub_self]
    rw [div_eq_div_iff hk0 h0]
    exact numerator_identity u k

end CollatzConjecture.CycleWordPower
