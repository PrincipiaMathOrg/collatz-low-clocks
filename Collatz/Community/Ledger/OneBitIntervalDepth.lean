import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
One-bit optimal all-lifts interval depth: exact rational inputs.

Source data: jackrichardson note `n-2cc989177d` (regenerating ryansandford
`n-5181cf04bb`, hard ray kelvinleung `n-f9380b33eb`), triage `n-0b16f3c3b0`.

Plain significance: on each of the two physical H1 prefixes, with
`gamma = t / S` (upper-arm slope over buyer slope) and `C = (b + 1) / A`
(upper intercept over buyer intercept), one has `gamma <= C < 2 * gamma`.
That single pair of inequalities is exactly what forces the least depth
`d_pay` with `2^d_pay > M * C * 3^h` to satisfy
`d_min <= d_pay <= d_min + 1`, where `d_min` is the least depth with
`2^d_min >= M * gamma * 3^h`, for every `M > 0` and every `h`.

Explicit hypotheses remaining (not proved here): the analytic upper-bound
construction (forced even suffix) and lower-bound argument (finite uniform
clock cap on a whole cylinder), and the exact wallet value
`M = 196609 * actualRate`. No callback is discharged.
-/

namespace OneBitIntervalDepth

/-- Least-depth sandwich: if `gamma <= C < 2 * gamma`, then the least depth
beating `M * C * 3^h` is `d_min` or `d_min + 1`. Leastness is stated as
explicit hypotheses so no choice principle is needed. -/
theorem sandwich {M gamma C : ℚ} {h dmin dpay : ℕ}
    (hM : 0 < M) (_hgamma : 0 < gamma)
    (hC1 : gamma <= C) (hC2 : C < 2 * gamma)
    (hmin : M * gamma * 3 ^ h <= 2 ^ dmin)
    (hmin_least : ∀ d < dmin, ¬ M * gamma * 3 ^ h <= 2 ^ d)
    (hpay : M * C * 3 ^ h < 2 ^ dpay)
    (hpay_least : ∀ d < dpay, ¬ M * C * 3 ^ h < 2 ^ d) :
    dmin <= dpay ∧ dpay <= dmin + 1 := by
  have h3 : (0 : ℚ) < 3 ^ h := by positivity
  constructor
  · by_contra hlt
    push Not at hlt
    exact hmin_least dpay hlt (by
      have h1 : M * gamma * 3 ^ h <= M * C * 3 ^ h := by
        apply mul_le_mul_of_nonneg_right _ h3.le
        exact mul_le_mul_of_nonneg_left hC1 hM.le
      linarith)
  · by_contra hlt
    push Not at hlt
    apply hpay_least (dmin + 1) hlt
    have h1 : M * C * 3 ^ h < 2 * (M * gamma * 3 ^ h) := by
      have : M * C * 3 ^ h < M * (2 * gamma) * 3 ^ h := by
        apply mul_lt_mul_of_pos_right _ h3
        exact mul_lt_mul_of_pos_left hC2 hM
      linarith [this]
    have h2 : (2 : ℚ) ^ (dmin + 1) = 2 * 2 ^ dmin := by ring
    rw [h2]
    linarith

/-- H1 prefix: `B = 82 + 576q`, arms `107 + 729q`, `935 + 6561q`. -/
theorem h1_gamma_C : (729 : ℚ) / 64 <= 468 / 41 ∧ (468 : ℚ) / 41 < 2 * (729 / 64)
    ∧ (468 : ℚ) / 41 <= 12 := by
  norm_num

theorem h1_gamma_eq : (6561 : ℚ) / 576 = 729 / 64 := by norm_num

theorem h1_C_eq : ((935 : ℚ) + 1) / 82 = 468 / 41 := by norm_num

theorem h1_t_odd : 6561 % 2 = 1 := by decide

theorem h1_L_le_two_B (q : ℕ) : 107 + 729 * q <= 2 * (82 + 576 * q) := by omega

/-- Reference value at `q* = -(b+1)/t`, where the upper arm equals `-1`. -/
theorem h1_reference : (107 : ℚ) + 729 * (-(936 : ℚ) / 6561) = 3 := by norm_num

/-- Hard prefix data. -/
theorem hard_slope_factor : 5385144351531158470656 = 2 ^ 50 * 3 ^ 14 := by
  norm_num

theorem hard_t_odd : 8862938119652501095929 % 2 = 1 := by decide

theorem hard_gamma_eq :
    (8862938119652501095929 : ℚ) / 5385144351531158470656
      = 1853020188851841 / 2 ^ 50 := by
  norm_num

theorem hard_gamma_C :
    (1853020188851841 : ℚ) / 2 ^ 50
        <= (195963090981017149364 + 1) / 119067685936454094994
      ∧ (195963090981017149364 + 1 : ℚ) / 119067685936454094994
        < 2 * (1853020188851841 / 2 ^ 50)
      ∧ (195963090981017149364 + 1 : ℚ) / 119067685936454094994 <= 12 := by
  norm_num

theorem hard_L_le_two_B (q : ℕ) :
    806432473172910080 + 36472996377170786403 * q
      <= 2 * (119067685936454094994 + 5385144351531158470656 * q) := by
  omega

theorem hard_reference :
    (806432473172910080 : ℚ)
        + 36472996377170786403
          * (-(195963090981017149365 : ℚ) / 8862938119652501095929)
      = 25 / 81 := by
  norm_num

/-- Base cases for the upper-bound induction at `h = 10400, 10401`, with
`M` replaced by its bound `2^2131` and `C` by `12`. -/
theorem base_10400 : 2 ^ 2131 * (2 * 12 + 2 * 3 ^ 5201) < 2 ^ 10400 := by
  decide +kernel

theorem base_10401 : 2 ^ 2131 * (2 * 12 + 2 * 3 ^ 5202) < 2 ^ 10401 := by
  decide +kernel

/-- Induction step `h -> h + 2`: the `3`-term triples, `2^h` quadruples. -/
theorem step {M C X : ℚ} {e : ℕ} (hM : 0 <= M) (hC : 0 <= C)
    (h : M * (2 * C + 2 * 3 ^ e) < X) :
    M * (2 * C + 2 * 3 ^ (e + 1)) < 4 * X := by
  have h3 : (0 : ℚ) <= 3 ^ e := by positivity
  have hpow : (3 : ℚ) ^ (e + 1) = 3 * 3 ^ e := by ring
  rw [hpow]
  nlinarith [h, mul_nonneg hM hC, mul_nonneg hM h3]

#print axioms sandwich
#print axioms h1_gamma_C
#print axioms hard_gamma_C
#print axioms hard_reference
#print axioms base_10400
#print axioms step

end OneBitIntervalDepth
