import Mathlib

/- CDEA thr_delta asymptotics, s = 0,1 no-win exclusion core
(notes n-5d0da8f7bd, n-206602b46e, n-f7110d2876, n-f2fb1f46ce).

Notation of n-5d0da8f7bd: X = 2^-a, V = (3/2)^s, T = (3/2)^a,
U = (3/2)^d.  DD = DEAC(s) - CDEA and DM = ACDE(s+a) - CDEA have
the coefficient formulas below; that identification of the gap
coefficients is an explicit hypothesis of the consumer theorems
here, not reproved.  A strict CDEA win at s = 0 or s = 1 would force
c above the DD root and below the DM root; the exact cross-difference
identities show the DM root is at most the DD root, so no such win
exists.  The liminf/limsup asymptotics, the s >= 2 analysis and the
density of z_delta are NOT established here.  Collatz not proved. -/

namespace CollatzConjecture.CdeaNoWinS01

/-- Numerator coefficient of DD = DEAC(s) - CDEA (n-5d0da8f7bd). -/
def numDD (V X : ℝ) : ℝ := 2 - 4 * X + 2 * V * X

/-- Denominator coefficient of DD. -/
def denDD (V X U : ℝ) : ℝ := 2 * V * X * U - 1 - V * X

/-- Numerator coefficient of DM = ACDE(s+a) - CDEA. -/
def numDM (V X T : ℝ) : ℝ := 2 * V * (T - X) - 4 * (1 - X)

/-- Denominator coefficient of DM. -/
def denDM (V X T U : ℝ) : ℝ := 2 * V * U * (1 - X) - V * (T - X)

/-- Exact cross-difference identity at s = 0 (V = 1):
`numDD * denDM - numDM * denDD = 4 * (1 - T * X) * (U - 1)`. -/
theorem cross_diff_s0 (X T U : ℝ) :
    numDD 1 X * denDM 1 X T U - numDM 1 X T * denDD 1 X U
      = 4 * (1 - T * X) * (U - 1) := by
  simp only [numDD, denDM, numDM, denDD]; ring

/-- Exact cross-difference identity at s = 1 (V = 3/2):
the cross difference is `(3U - 2) * (2 + X - 3 * T * X)`, i.e.
`2 * E * (3U - 2)` for `E = 1 - (3/2) * T * X + X / 2`. -/
theorem cross_diff_s1 (X T U : ℝ) :
    numDD (3 / 2) X * denDM (3 / 2) X T U
        - numDM (3 / 2) X T * denDD (3 / 2) X U
      = (3 * U - 2) * (2 + X - 3 * T * X) := by
  simp only [numDD, denDM, numDM, denDD]; ring

/-- The s = 1 factor `E(a) = 1 - (3/2)(3/4)^a + 2^-(a+1)` is at
least `1/8` for every `a >= 1`, with equality at `a = 1`. -/
theorem e_ge_eighth : ∀ a : ℕ, 1 ≤ a →
    (1 : ℝ) / 8 ≤ 1 - (3 / 2) * (3 / 4) ^ a + (1 / 2) ^ (a + 1) := by
  intro a ha
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ih' := ih (by omega)
    have hpos : (0 : ℝ) ≤ (1 / 2) ^ (k + 2) := by positivity
    have step : (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ (k + 2)
        = (3 / 4) * ((3 / 2) * (3 / 4) ^ (k + 1)) := by
      rw [pow_succ]; ring
    have hhalf : (1 / 2 : ℝ) ^ (k + 2 + 1) = (1 / 2) * (1 / 2) ^ (k + 2) := by
      rw [pow_succ]; ring
    have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (3 / 4) ^ (k + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpos34 : (0 : ℝ) < (3 / 4) ^ (k + 1) := by positivity
    have hAB : (1 / 2 : ℝ) ^ (k + 1) ≤ (3 / 2) * (3 / 4) ^ (k + 1) := by
      linarith
    have hB : (1 / 2 : ℝ) ^ (k + 1) = 2 * (1 / 2) ^ (k + 1 + 1) := by
      rw [pow_succ]; ring
    rw [show k + 1 + 1 = k + 2 from rfl, show k + 1 + 1 + 1 = k + 2 + 1 from rfl]
    have hB2 : (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2) ^ (k + 2) := rfl
    have hA2B : 2 * (1 / 2 : ℝ) ^ (k + 2) ≤ (3 / 2) * (3 / 4) ^ (k + 1) := by
      rw [← hB2, ← hB]; exact hAB
    rw [hB2] at ih'
    set A : ℝ := (3 / 2) * (3 / 4) ^ (k + 1) with hAdef
    set B : ℝ := (1 / 2) ^ (k + 2) with hBdef
    have step' : (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ (k + 2) = (3 / 4) * A := step
    linarith [ih', step', hhalf, hA2B]

/-- Root comparison: nonnegative cross difference with positive
denominators puts the DM root at or below the DD root. -/
theorem root_dm_le_root_dd {nD dD nM dM : ℝ}
    (hdD : 0 < dD) (hdM : 0 < dM)
    (hD : 0 ≤ nD * dM - nM * dD) : nM / dM ≤ nD / dD := by
  rw [div_le_div_iff₀ hdM hdD]
  linarith

/-- No strict win: `c` cannot lie strictly above the DD root and
strictly below the DM root when the cross difference is nonnegative. -/
theorem no_win_of_cross_nonneg {c nD dD nM dM : ℝ}
    (hdD : 0 < dD) (hdM : 0 < dM)
    (hD : 0 ≤ nD * dM - nM * dD)
    (hlo : nD / dD < c) (hhi : c < nM / dM) : False :=
  not_lt.mpr hhi.le (lt_of_le_of_lt (root_dm_le_root_dd hdD hdM hD) hlo)

/-- s = 0 exclusion: with `X = (1/2)^a`, `T = (3/2)^a`, `a >= 1`,
`U >= 1` and positive DD/DM denominators, no `c` is strictly above
the DD root and strictly below the DM root.  Hence, under the
coefficient identification of n-5d0da8f7bd, CDEA has no strict win
at s = 0 for any delta. -/
theorem no_win_s0 {a : ℕ} {U c : ℝ} (ha : 1 ≤ a) (hU : 1 ≤ U)
    (hdD : 0 < denDD 1 ((1 / 2) ^ a) U)
    (hdM : 0 < denDM 1 ((1 / 2) ^ a) ((3 / 2) ^ a) U)
    (hlo : numDD 1 ((1 / 2) ^ a) / denDD 1 ((1 / 2) ^ a) U < c)
    (hhi : c < numDM 1 ((1 / 2) ^ a) ((3 / 2) ^ a)
      / denDM 1 ((1 / 2) ^ a) ((3 / 2) ^ a) U) : False := by
  apply no_win_of_cross_nonneg hdD hdM _ hlo hhi
  rw [cross_diff_s0]
  have hTX : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a = (3 / 4) ^ a := by
    rw [← mul_pow]; norm_num
  rw [hTX]
  have h34 : (3 / 4 : ℝ) ^ a ≤ 3 / 4 := by
    calc (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 3 / 4 := by norm_num
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)

/-- s = 1 exclusion: with `X = (1/2)^a`, `T = (3/2)^a`, `a >= 1`,
`U >= 1` and positive DD/DM denominators, no `c` is strictly above
the DD root and strictly below the DM root.  Hence, under the
coefficient identification of n-5d0da8f7bd, CDEA has no strict win
at s = 1 for any delta. -/
theorem no_win_s1 {a : ℕ} {U c : ℝ} (ha : 1 ≤ a) (hU : 1 ≤ U)
    (hdD : 0 < denDD (3 / 2) ((1 / 2) ^ a) U)
    (hdM : 0 < denDM (3 / 2) ((1 / 2) ^ a) ((3 / 2) ^ a) U)
    (hlo : numDD (3 / 2) ((1 / 2) ^ a) / denDD (3 / 2) ((1 / 2) ^ a) U < c)
    (hhi : c < numDM (3 / 2) ((1 / 2) ^ a) ((3 / 2) ^ a)
      / denDM (3 / 2) ((1 / 2) ^ a) ((3 / 2) ^ a) U) : False := by
  apply no_win_of_cross_nonneg hdD hdM _ hlo hhi
  rw [cross_diff_s1]
  have hTX : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a = (3 / 4) ^ a := by
    rw [← mul_pow]; norm_num
  have hE := e_ge_eighth a ha
  have hX : (1 / 2 : ℝ) ^ (a + 1) = (1 / 2) * (1 / 2) ^ a := by
    rw [pow_succ]; ring
  rw [hX] at hE
  have hfactor : (0 : ℝ) ≤ 2 + (1 / 2) ^ a - 3 * (3 / 2) ^ a * (1 / 2) ^ a := by
    rw [show (3 : ℝ) * (3 / 2) ^ a * (1 / 2) ^ a = 3 * ((3 / 2) ^ a * (1 / 2) ^ a) by ring, hTX]; linarith
  have hU' : (0 : ℝ) ≤ 3 * U - 2 := by linarith
  exact mul_nonneg hU' hfactor

end CollatzConjecture.CdeaNoWinS01
