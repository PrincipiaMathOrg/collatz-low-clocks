import Mathlib
import Collatz.Community.Ledger.CdeaGapTail

/-! [lean-c] Stage3 for lean-febf58d527c2: concrete parametrisation
X=2^-a, Y=2^-(s+delta), U=(3/2)^d, V=(3/2)^s; product formula and
the resulting necessary power inequality for strict winning.
Full delta=4..9 components NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem prod_formula (a d s delta : ℕ) :
    (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ s * (1 / 2) ^ (s + delta)
      = 3 ^ (s + d) / 2 ^ (a + d + 2 * s + delta) := by
  have hn : (3 : ℝ) ^ d * 3 ^ s = 3 ^ (s + d) := by
    rw [← pow_add]; congr 1; omega
  have hd : (2 : ℝ) ^ a * 2 ^ d * 2 ^ s * 2 ^ (s + delta)
      = 2 ^ (a + d + 2 * s + delta) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  calc (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ s * (1 / 2) ^ (s + delta)
      = ((3 : ℝ) ^ d * 3 ^ s)
          / (2 ^ a * 2 ^ d * 2 ^ s * 2 ^ (s + delta)) := by
        rw [div_pow, div_pow, div_pow, div_pow]
        field_simp [pow_ne_zero]
        ring
    _ = 3 ^ (s + d) / 2 ^ (a + d + 2 * s + delta) := by
        rw [hn, hd]

theorem pow_lt_of_gaps_neg {a d s delta : ℕ} {c : ℝ} (ha : 1 ≤ a) (hdelta : 1 ≤ delta)
    (hc : 0 < c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + delta)) ((3 / 2) ^ d)
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + delta)) ((3 / 2) ^ d)
      ((3 / 2) ^ s) c < 0) :
    (2 : ℝ) ^ (a + d + 2 * s + delta) < 3 ^ (s + d) := by
  have hX0 : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have hX1 : (1 / 2 : ℝ) ^ a < 1 := by
    apply pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hY1 : (1 / 2 : ℝ) ^ (s + delta) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hprod := prod_gt_one_of_gaps_neg hX0 hX1 hY1 (by linarith) hA hD
  rw [prod_formula] at hprod
  have hpos : (0 : ℝ) < 2 ^ (a + d + 2 * s + delta) := by positivity
  rw [lt_div_iff₀ hpos] at hprod
  linarith

end CollatzConjecture.CdeaGap
