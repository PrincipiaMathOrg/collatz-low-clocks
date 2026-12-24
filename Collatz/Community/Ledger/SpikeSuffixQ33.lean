import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Pow

/-!
Spike suffix Q >= 33 exact rational lemma (lean-0e8a6e46e0e7).

Analogous to the landed `SpikeSuffixQ30.q_ge_30` (80000 / Q >= 30),
which is specific and not general.  Abstract rational core only:
identification with spike/suffix quantities, the census, Below,
both Row314 callbacks and ChartAsk remain explicit unproved links.

Exact threshold, verified by rational arithmetic:
`2 * (2/3)^32 = 8589934592 / 1853020188851841
  > 5953 / 1600000000 = 1.1906 / 320000
  >= 2 * (2/3)^33`.
-/

namespace SpikeSuffixQ33

/-- Rational core: a suffix multiplier `2^D * (2/3)^Q` with `D >= 1`
that is at most `1.1906 / 320000` forces `Q >= 33`. -/
theorem q_ge_33 {D Q : ℕ} (hD : 1 ≤ D)
    (h : (2 : ℚ) ^ D * (2 / 3) ^ Q ≤ 11906 / (10000 * 320000)) :
    33 ≤ Q := by
  by_contra hlt
  push_neg at hlt
  have hQ : Q ≤ 32 := by omega
  have hsplit : (2 / 3 : ℚ) ^ 32 = (2 / 3) ^ Q * (2 / 3) ^ (32 - Q) := by
    rw [← pow_add]; congr 1; omega
  have hle1 : (2 / 3 : ℚ) ^ (32 - Q) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : (2 / 3 : ℚ) ^ 32 ≤ (2 / 3) ^ Q := by
    rw [hsplit]
    exact mul_le_of_le_one_right (by positivity) hle1
  have hD2 : (2 : ℚ) ≤ 2 ^ D := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  have hge : (2 : ℚ) * (2 / 3) ^ 32 ≤ 2 ^ D * (2 / 3) ^ Q :=
    mul_le_mul hD2 hpow (by positivity) (by positivity)
  norm_num at hge
  linarith

/-- Alpha form, with every dynamical quantity an explicit hypothesis:
if a peak `alpha > 320000` ends at `alphaEnd <= 1.1906` via the exact
suffix multiplier `2^D * (2/3)^Q` with `D >= 1`, then `Q >= 33`. -/
theorem q_ge_33_of_peak {D Q : ℕ} {alpha alphaEnd : ℚ}
    (hD : 1 ≤ D)
    (hpeak : 320000 < alpha)
    (hend : alphaEnd ≤ 11906 / 10000)
    (hmul : alphaEnd = alpha * ((2 : ℚ) ^ D * (2 / 3) ^ Q)) :
    33 ≤ Q := by
  apply q_ge_33 hD
  have hpos : (0 : ℚ) < (2 : ℚ) ^ D * (2 / 3) ^ Q := by positivity
  have hlt : ((2 : ℚ) ^ D * (2 / 3) ^ Q) * 320000
      < ((2 : ℚ) ^ D * (2 / 3) ^ Q) * alpha :=
    mul_lt_mul_of_pos_left hpeak hpos
  have hle : ((2 : ℚ) ^ D * (2 / 3) ^ Q) * alpha ≤ 11906 / 10000 := by
    rw [mul_comm] at hmul
    rw [← hmul]
    exact hend
  have hbound : ((2 : ℚ) ^ D * (2 / 3) ^ Q) * 320000 < 11906 / 10000 :=
    lt_of_lt_of_le hlt hle
  have h320 : (0 : ℚ) < 320000 := by norm_num
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 10000 * 320000)]
  linarith

#print axioms q_ge_33
#print axioms q_ge_33_of_peak

end SpikeSuffixQ33
