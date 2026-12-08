import Collatz.Ledger.ShortcutEndpointHarmonic

/-! # Pointwise and finite harmonic decrements at shortcut time -/

namespace CollatzConjecture

open Finset Function

/-- The weighted reciprocal difference made by the next shortcut input. -/
noncomputable def shortcutEndpointDecrement (j n : ℕ) : ℝ :=
  let y := shortcutStep^[j] n
  if Odd y then
    ((3 : ℝ) ^ shortcutOddCount j n / (2 : ℝ) ^ j) / ((y : ℝ) * (3 * (y : ℝ) + 1))
  else 0

/-- The survival contribution loses the displayed reciprocal amount at
an odd endpoint and is unchanged at an even endpoint. -/
theorem shortcutSurvival_div_sub_succ_eq_endpointDecrement (j : ℕ) {n : ℕ} (hn : 0 < n) :
    shortcutSurvival j n / (n : ℝ) - shortcutSurvival (j + 1) n / (n : ℝ) =
      shortcutEndpointDecrement j n := by
  let y := shortcutStep^[j] n
  have hplus : shortcutPrefixCorrection (j + 1) n = shortcutPrefixCorrection j n + shortcutLogCorrection y := by
    rw [shortcutPrefixCorrection_add]
    simp [shortcutPrefixCorrection, y]
  have hs : shortcutSurvival (j + 1) n = shortcutSurvival j n * Real.exp (-shortcutLogCorrection y) := by
    unfold shortcutSurvival
    rw [hplus, show -(shortcutPrefixCorrection j n + shortcutLogCorrection y) =
      -shortcutPrefixCorrection j n + -shortcutLogCorrection y by ring, Real.exp_add]
  calc
    _ = (shortcutSurvival j n / (n : ℝ)) * (1 - Real.exp (-shortcutLogCorrection y)) := by
      rw [hs]
      ring
    _ = _ := by
      rw [shortcutSurvival_div_eq_endpoint j hn]
      let A : ℝ := (3 : ℝ) ^ shortcutOddCount j n / (2 : ℝ) ^ j
      change (A / (y : ℝ)) * (1 - Real.exp (-shortcutLogCorrection y)) =
        if Odd y then A / ((y : ℝ) * (3 * (y : ℝ) + 1)) else 0
      by_cases he : Even y
      · have hnodd : ¬ Odd y := Nat.not_odd_iff_even.mpr he
        simp [shortcutLogCorrection, he, hnodd]
      · have ho := Nat.not_even_iff_odd.mp he
        have hyR : (0 : ℝ) < y := by exact_mod_cast ho.pos
        have hY : 0 < 1 + 1 / (3 * (y : ℝ)) := by positivity
        rw [shortcutLogCorrection, ite_eq_right he, ite_eq_left ho, Real.exp_neg, Real.exp_log hY]
        have hthree : (3 * (y : ℝ)) ≠ 0 := by positivity
        have hloss : 1 - (1 + 1 / (3 * (y : ℝ)))⁻¹ = 1 / (3 * (y : ℝ) + 1) := by
          field_simp [hthree, hY.ne']
          ring
        rw [hloss, div_mul_div_comm, mul_one]

/-- The per-step decrements telescope along a finite trajectory. -/
theorem shortcutSurvival_div_sub_from_one_eq_endpointDecrement_sum (M : ℕ) {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / (n : ℝ) - shortcutSurvival M n / (n : ℝ) =
      ∑ j ∈ range M, shortcutEndpointDecrement j n := by
  induction M with
  | zero => simp [shortcutSurvival, shortcutPrefixCorrection]
  | succ j ih =>
    rw [sum_range_succ, ← ih, ← shortcutSurvival_div_sub_succ_eq_endpointDecrement j hn]
    ring

/-- Summing the telescoping identity over a fixed positive source interval
allows the finite time sum to be taken first. -/
theorem harmonicSum_one_sub_shortcutSurvival_eq_endpointDecrement_sum (M X : ℕ) :
    harmonicSum (fun _ => 1) X - harmonicSum (shortcutSurvival M) X =
      ∑ j ∈ range M, ∑ n ∈ Icc 1 X, shortcutEndpointDecrement j n := by
  unfold harmonicSum
  rw [← sum_sub_distrib]
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ j ∈ range M, shortcutEndpointDecrement j n := by
      apply sum_congr rfl
      intro n hn
      exact shortcutSurvival_div_sub_from_one_eq_endpointDecrement_sum M (mem_Icc.mp hn).1
    _ = _ := sum_comm

end CollatzConjecture
