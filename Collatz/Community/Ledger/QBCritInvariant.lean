import Mathlib

/-!
# Q(B) crit invariant (abstract recurrence)

For `0 < c`, binary `q j ≤ 1`, increments `cj j ≤ c`, and a sequence `B`
with `B 0 = 0` and `B (j+1) = (3 ^ q j * B j + cj j) / 2`, we prove
`B t ≤ 2 * c * (3/2) ^ k t - c`, where `k t = ∑ j ∈ Finset.range t, q j`
counts the ones among the first `t` steps.  A sandwich corollary rewrites
the bound in the `(b - beta) / alpha` form.

Abstract recurrence only: no flip realisation, no census constants, and
ChartAsk is not claimed.  Explicit hypotheses only.
-/

namespace QBCritInvariant

/-- The crit invariant: `B t ≤ 2c(3/2)^{k_t} - c`. -/
theorem crit_invariant {c : ℝ} (hc : 0 < c) {q : ℕ → ℕ} (hq : ∀ j, q j ≤ 1)
    {cj B : ℕ → ℝ} (hcj : ∀ j, cj j ≤ c) (hB0 : B 0 = 0)
    (hB : ∀ j, B (j + 1) = ((3 : ℝ) ^ q j * B j + cj j) / 2) (t : ℕ) :
    B t ≤ 2 * c * (3 / 2 : ℝ) ^ (∑ j ∈ Finset.range t, q j) - c := by
  induction t with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one, hB0]
      linarith
  | succ t ih =>
      rw [Finset.sum_range_succ, hB t]
      have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (∑ j ∈ Finset.range t, q j) :=
        one_le_pow₀ (by norm_num)
      have hqt : q t ≤ 1 := hq t
      interval_cases q t
      · -- q t = 0: B (t+1) = (B t + cj t) / 2 ≤ c (3/2)^{k_t} ≤ 2c (3/2)^{k_t} - c
        simp only [pow_zero, one_mul, add_zero]
        have h1 : B t + cj t ≤ 2 * c * (3 / 2 : ℝ) ^ (∑ j ∈ Finset.range t, q j) := by
          linarith [ih, hcj t]
        have h2 : c ≤ c * (3 / 2 : ℝ) ^ (∑ j ∈ Finset.range t, q j) := by
          calc c = c * 1 := (mul_one c).symm
            _ ≤ c * (3 / 2 : ℝ) ^ (∑ j ∈ Finset.range t, q j) :=
                mul_le_mul_of_nonneg_left hpow hc.le
        linarith
      · -- q t = 1: equality-shaped step
        have hpow1 : (3 / 2 : ℝ) ^ (∑ j ∈ Finset.range t, q j + 1)
            = (3 / 2) * (3 / 2 : ℝ) ^ (∑ j ∈ Finset.range t, q j) := by
          rw [pow_succ]; ring
        rw [hpow1]
        simp only [pow_one]
        linarith [ih, hcj t]

/-- Sandwich corollary: if `beta ≤ 2c(3/2)^k - c` and `alpha = 3^k / 2^L`,
then `(b - beta) / alpha ≥ -2^L (2c / 2^k - (c + b) / 3^k)`. -/
theorem sandwich {c b beta : ℝ} {k L : ℕ}
    (hbeta : beta ≤ 2 * c * (3 / 2 : ℝ) ^ k - c) :
    -((2 : ℝ) ^ L * (2 * c / (2 : ℝ) ^ k - (c + b) / (3 : ℝ) ^ k))
      ≤ (b - beta) / ((3 : ℝ) ^ k / (2 : ℝ) ^ L) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := pow_pos (by norm_num) k
  have h2 : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have halpha : (0 : ℝ) < (3 : ℝ) ^ k / (2 : ℝ) ^ L := div_pos h3 h2
  rw [le_div_iff₀ halpha]
  have h32 : (3 / 2 : ℝ) ^ k = (3 : ℝ) ^ k / (2 : ℝ) ^ k := by
    rw [div_pow]
  have key : (b - (2 * c * (3 / 2 : ℝ) ^ k - c)) ≤ b - beta := by linarith
  have hmul : -((2 : ℝ) ^ L * (2 * c / (2 : ℝ) ^ k - (c + b) / (3 : ℝ) ^ k))
        * ((3 : ℝ) ^ k / (2 : ℝ) ^ L)
      = b + c - 2 * c * (3 / 2 : ℝ) ^ k := by
    rw [h32]
    field_simp
    ring
  rw [hmul]
  linarith

#print axioms crit_invariant
#print axioms sandwich

end QBCritInvariant
