import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Pow

/-!
Spike suffix Q >= 35 exact rational lemma (lean-50292a8dd903).

Analogous to the landed `SpikeSuffixQ33.q_ge_33` (320000 / Q >= 33),
which is specific and not general in the threshold. Abstract rational
core only: identification with spike/suffix quantities, the census,
Below, both Row314 callbacks and ChartAsk remain explicit unproved links.

Exact threshold, verified by rational arithmetic:
`2 * (2/3)^34 = 34359738368 / 16677181699666569
  > 5953 / 3200000000 = 1.1906 / 640000
  >= 2 * (2/3)^35`.
-/

namespace SpikeSuffixQ35

/-- Rational core: a suffix multiplier `2^D * (2/3)^Q` with `D >= 1`
that is at most `1.1906 / 640000` forces `Q >= 35`. -/
theorem q_ge_35 {D Q : ℕ} (hD : 1 ≤ D)
    (h : (2 : ℚ) ^ D * (2 / 3) ^ Q ≤ 11906 / (10000 * 640000)) :
    35 ≤ Q := by
  by_contra hlt
  push_neg at hlt
  have hQ : Q ≤ 34 := by omega
  have hsplit : (2 / 3 : ℚ) ^ 34 = (2 / 3) ^ Q * (2 / 3) ^ (34 - Q) := by
    rw [← pow_add]; congr 1; omega
  have hle1 : (2 / 3 : ℚ) ^ (34 - Q) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : (2 / 3 : ℚ) ^ 34 ≤ (2 / 3) ^ Q := by
    rw [hsplit]
    exact mul_le_of_le_one_right (by positivity) hle1
  have hD2 : (2 : ℚ) ≤ 2 ^ D := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  have hge : (2 : ℚ) * (2 / 3) ^ 34 ≤ 2 ^ D * (2 / 3) ^ Q :=
    mul_le_mul hD2 hpow (by positivity) (by positivity)
  norm_num at hge
  linarith

/-- Alpha form, with every dynamical quantity an explicit hypothesis:
if a peak `alpha > 640000` ends at `alphaEnd <= 1.1906` via the exact
suffix multiplier `2^D * (2/3)^Q` with `D >= 1`, then `Q >= 35`. -/
theorem q_ge_35_of_peak {D Q : ℕ} {alpha alphaEnd : ℚ}
    (hD : 1 ≤ D)
    (hpeak : 640000 < alpha)
    (hend : alphaEnd ≤ 11906 / 10000)
    (hmul : alphaEnd = alpha * ((2 : ℚ) ^ D * (2 / 3) ^ Q)) :
    35 ≤ Q := by
  apply q_ge_35 hD
  have hpos : (0 : ℚ) < (2 : ℚ) ^ D * (2 / 3) ^ Q := by positivity
  have hlt : ((2 : ℚ) ^ D * (2 / 3) ^ Q) * 640000
      < ((2 : ℚ) ^ D * (2 / 3) ^ Q) * alpha :=
    mul_lt_mul_of_pos_left hpeak hpos
  have hle : ((2 : ℚ) ^ D * (2 / 3) ^ Q) * alpha ≤ 11906 / 10000 := by
    rw [mul_comm] at hmul
    rw [← hmul]
    exact hend
  have hbound : ((2 : ℚ) ^ D * (2 / 3) ^ Q) * 640000 < 11906 / 10000 :=
    lt_of_lt_of_le hlt hle
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 10000 * 640000)]
  linarith

#print axioms q_ge_35
#print axioms q_ge_35_of_peak

end SpikeSuffixQ35
