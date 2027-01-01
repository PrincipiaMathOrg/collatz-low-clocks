import Mathlib

namespace CollatzConjecture.FrontierTailSharesEmber10

/-- Mass identities from n-c9a8761216: `B* = 149513` splits as
`g ≥ 1` mass `19745`, `g = 0` mass `25106`, `g ≤ -1` mass `104662`;
the good-set numerator is `149513 - 19745 - 23832 = 105936` and the
good `g ≤ -1` numerator is `104662 - 23832 = 80830`. -/
theorem mass_identities :
    19745 + 25106 + 104662 = 149513 ∧
    149513 - 19745 - 23832 = 105936 ∧
    104662 - 23832 = 80830 := by
  norm_num

/-- `B*` share of `g ≥ 1`: `19745 / 149513 = 13.2062…%`. -/
theorem share_ge1_Bstar :
    (132062 : ℚ) / 1000000 ≤ 19745 / 149513 ∧
    (19745 : ℚ) / 149513 ≤ 132063 / 1000000 := by
  norm_num

/-- `B*` share of `g = 0`: `25106 / 149513 = 16.7918…%`
(the note's `16.7919%` is the round-up of `16.791851…%`). -/
theorem share_g0_Bstar :
    (167918 : ℚ) / 1000000 ≤ 25106 / 149513 ∧
    (25106 : ℚ) / 149513 ≤ 167919 / 1000000 := by
  norm_num

/-- `B*` share of `g ≤ -1`: `104662 / 149513 = 70.0019…%`. -/
theorem share_gle_Bstar :
    (700019 : ℚ) / 1000000 ≤ 104662 / 149513 ∧
    (104662 : ℚ) / 149513 ≤ 700020 / 1000000 := by
  norm_num

/-- `B*` share cap for `v ≥ 5`: at most the `B` mass `23832` over `B*`,
since sharpening only decreases node weights: `≤ 15.9398%`. -/
theorem share_v5_cap_Bstar :
    (23832 : ℚ) / 149513 ≤ 159398 / 1000000 ∧
    (159397 : ℚ) / 1000000 ≤ 23832 / 149513 := by
  norm_num

/-- Bad set `{v ≥ 5} ∪ {g ≥ 1}` has `B*` share at most `29.1460%`
(union bound over the two caps above). -/
theorem share_bad_cap_Bstar :
    ((19745 + 23832 : ℕ) : ℚ) / 149513 ≤ 291460 / 1000000 := by
  norm_num

/-- Good set `{v ≤ 4, g ≤ 0}` carries at least `70.8540%` of `B*`. -/
theorem share_good_lb_Bstar :
    (708540 : ℚ) / 1000000 ≤ ((149513 - 19745 - 23832 : ℕ) : ℚ) / 149513 := by
  norm_num

/-- Good `g ≤ -1` nodes carry at least `54.0621%` of `B*`:
`104662 / 149513 - 23832 / 149513 = 80830 / 149513 ≥ 0.540621`. -/
theorem share_good_gle_lb_Bstar :
    (540621 : ℚ) / 1000000 ≤ ((104662 - 23832 : ℕ) : ℚ) / 149513 := by
  norm_num

/-- `B`-share of `g ≥ 1`: `19745 / 831867 = 2.3735…%`. -/
theorem share_ge1_B :
    (23735 : ℚ) / 1000000 ≤ 19745 / 831867 ∧
    (19745 : ℚ) / 831867 ≤ 23736 / 1000000 := by
  norm_num

/-- `B`-share of `g = 0`: `25106 / 831867 = 3.0180…%`. -/
theorem share_g0_B :
    (30180 : ℚ) / 1000000 ≤ 25106 / 831867 ∧
    (25106 : ℚ) / 831867 ≤ 30181 / 1000000 := by
  norm_num

/-- `B`-share of `v ≥ 5`: `23832 / 831867 = 2.8648…%`. -/
theorem share_v5_B :
    (28648 : ℚ) / 1000000 ≤ 23832 / 831867 ∧
    (23832 : ℚ) / 831867 ≤ 28649 / 1000000 := by
  norm_num

/-- Abstract conditional block factor from n-c9a8761216 §4: if the
`g = 0` good share is at least `0.167919`, the good `g ≤ -1` share is at
least `0.540621`, `p > 1/2`, and `M > 0`, then the five-step factor
`1 - a (2p - 1) - b (2p - 1) / M` is at most
`1 - 0.167919 (2p - 1) - 0.540621 (2p - 1) / M`. -/
theorem block_factor_le {a b p M : ℝ}
    (ha : (167919 : ℝ) / 1000000 ≤ a) (hb : (540621 : ℝ) / 1000000 ≤ b)
    (hp : (1 : ℝ) / 2 < p) (hM : 0 < M) :
    1 - a * (2 * p - 1) - b * ((2 * p - 1) / M) ≤
    1 - ((167919 : ℝ) / 1000000) * (2 * p - 1) -
      ((540621 : ℝ) / 1000000) * ((2 * p - 1) / M) := by
  have h2p : (0 : ℝ) < 2 * p - 1 := by linarith
  have h1 : ((167919 : ℝ) / 1000000) * (2 * p - 1) ≤ a * (2 * p - 1) :=
    mul_le_mul_of_nonneg_right ha (le_of_lt h2p)
  have hdiv : (0 : ℝ) ≤ (2 * p - 1) / M := div_nonneg (le_of_lt h2p) (le_of_lt hM)
  have h2 : ((540621 : ℝ) / 1000000) * ((2 * p - 1) / M) ≤
      b * ((2 * p - 1) / M) :=
    mul_le_mul_of_nonneg_right hb hdiv
  linarith

/-- `1 / 2 < log₃ 2`, since `log 3 < 2 log 2 = log 4`. -/
theorem half_lt_logb_three_two : (1 : ℝ) / 2 < Real.logb 3 2 := by
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  show (1 : ℝ) / 2 < Real.log 2 / Real.log 3
  rw [lt_div_iff₀ h3]
  have hlt : Real.log 3 < 2 * Real.log 2 := by
    have h := Real.log_lt_log (x := (3 : ℝ)) (y := (2 : ℝ) ^ 2)
      (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h
  linarith

/-- Instantiation at the exact `B*` shares. The exact `g = 0` share is
`25106 / 149513 = 0.16791851…`, below the note's rounded constant
`0.167919`, so the witnessed decimal lower bound is `0.167918`;
the good `g ≤ -1` share `80830 / 149513 = 0.54062189…` does witness
`0.540621`. -/
theorem block_factor_Bstar {M : ℝ} (hM : 0 < M) :
    1 - ((25106 : ℝ) / 149513) * (2 * Real.logb 3 2 - 1) -
      ((80830 : ℝ) / 149513) * ((2 * Real.logb 3 2 - 1) / M) ≤
    1 - ((167918 : ℝ) / 1000000) * (2 * Real.logb 3 2 - 1) -
      ((540621 : ℝ) / 1000000) * ((2 * Real.logb 3 2 - 1) / M) := by
  have haR : (167918 : ℝ) / 1000000 ≤ (25106 : ℝ) / 149513 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    norm_num
  have hbR : (540621 : ℝ) / 1000000 ≤ (80830 : ℝ) / 149513 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    norm_num
  have hp := half_lt_logb_three_two
  have h2p : (0 : ℝ) < 2 * Real.logb 3 2 - 1 := by linarith
  have h1 : ((167918 : ℝ) / 1000000) * (2 * Real.logb 3 2 - 1) ≤
      ((25106 : ℝ) / 149513) * (2 * Real.logb 3 2 - 1) :=
    mul_le_mul_of_nonneg_right haR (le_of_lt h2p)
  have hdiv : (0 : ℝ) ≤ (2 * Real.logb 3 2 - 1) / M :=
    div_nonneg (le_of_lt h2p) (le_of_lt hM)
  have h2 : ((540621 : ℝ) / 1000000) * ((2 * Real.logb 3 2 - 1) / M) ≤
      ((80830 : ℝ) / 149513) * ((2 * Real.logb 3 2 - 1) / M) :=
    mul_le_mul_of_nonneg_right hbR hdiv
  linarith

end CollatzConjecture.FrontierTailSharesEmber10
