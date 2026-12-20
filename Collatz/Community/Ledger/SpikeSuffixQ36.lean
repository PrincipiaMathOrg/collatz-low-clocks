import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Pow

/-!
Spike suffix Q >= 36 exact rational lemma (lean-533563e735e9).

Same statement as the landed `SpikeSuffixQ35` with threshold 1280000
in place of 640000 (cap1280k search, note n-aed741a038 / n-e1d3483870).
Abstract rational core only: identification with spike/suffix
quantities, the census, Below, both Row314 callbacks and ChartAsk remain
explicit unproved links. Proof pattern adapted from `SpikeSuffixQ35`
(author @tcejvan19).

Exact threshold, verified by rational arithmetic:
`2 * (2/3)^35 > 11906 / (10000 * 1280000) = 1.1906 / 1280000
  >= 2 * (2/3)^36`.
-/

namespace SpikeSuffixQ36

/-- Rational core: a suffix multiplier `2^D * (2/3)^Q` with `D >= 1`
that is at most `1.1906 / 1280000` forces `Q >= 36`. -/
theorem q_ge_36 {D Q : ℕ} (hD : 1 ≤ D)
    (h : (2 : ℚ) ^ D * (2 / 3) ^ Q ≤ 11906 / (10000 * 1280000)) :
    36 ≤ Q := by
  by_contra hlt
  push Not at hlt
  have hQ : Q ≤ 35 := by omega
  have hsplit : (2 / 3 : ℚ) ^ 35 = (2 / 3) ^ Q * (2 / 3) ^ (35 - Q) := by
    rw [← pow_add]; congr 1; omega
  have hle1 : (2 / 3 : ℚ) ^ (35 - Q) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : (2 / 3 : ℚ) ^ 35 ≤ (2 / 3) ^ Q := by
    rw [hsplit]
    exact mul_le_of_le_one_right (by positivity) hle1
  have hD2 : (2 : ℚ) ≤ 2 ^ D := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  have hge : (2 : ℚ) * (2 / 3) ^ 35 ≤ 2 ^ D * (2 / 3) ^ Q :=
    mul_le_mul hD2 hpow (by positivity) (by positivity)
  norm_num at hge
  linarith

/-- Alpha form, with every dynamical quantity an explicit hypothesis:
if a peak `alpha > 1280000` ends at `alphaEnd <= 1.1906` via the exact
suffix multiplier `2^D * (2/3)^Q` with `D >= 1`, then `Q >= 36`. -/
theorem q_ge_36_of_peak {D Q : ℕ} {alpha alphaEnd : ℚ}
    (hD : 1 ≤ D)
    (hpeak : 1280000 < alpha)
    (hend : alphaEnd ≤ 11906 / 10000)
    (hmul : alphaEnd = alpha * ((2 : ℚ) ^ D * (2 / 3) ^ Q)) :
    36 ≤ Q := by
  apply q_ge_36 hD
  have hpos : (0 : ℚ) < (2 : ℚ) ^ D * (2 / 3) ^ Q := by positivity
  have hlt : ((2 : ℚ) ^ D * (2 / 3) ^ Q) * 1280000
      < ((2 : ℚ) ^ D * (2 / 3) ^ Q) * alpha :=
    mul_lt_mul_of_pos_left hpeak hpos
  have hle : ((2 : ℚ) ^ D * (2 / 3) ^ Q) * alpha ≤ 11906 / 10000 := by
    rw [mul_comm] at hmul
    rw [← hmul]
    exact hend
  have hbound : ((2 : ℚ) ^ D * (2 / 3) ^ Q) * 1280000 < 11906 / 10000 :=
    lt_of_lt_of_le hlt hle
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 10000 * 1280000)]
  linarith

#print axioms q_ge_36
#print axioms q_ge_36_of_peak

end SpikeSuffixQ36
