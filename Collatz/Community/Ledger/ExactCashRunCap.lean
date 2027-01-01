import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace CollatzConjecture.ExactCashRunCap

/-- Exact-integer cash/run-cap skeleton (n-4b346044a1, n-89af974a26).
Abstract lemmas only: Gamma, coverage, Step-on-S membership and the
identification of `Jmax`/`R` with concrete anchors are caller hypotheses,
not established here. `K = 196609`. -/
def K : ℕ := 196609

/-- Cash inequality in exact exponential form:
`27K * (3/2)^j < 2^(t+2-g)`. -/
def Cash (j g t : ℤ) : Prop :=
  27 * (K : ℝ) * (3 / 2 : ℝ) ^ j < (2 : ℝ) ^ (t + 2 - g)

/-- Cash equivalence with the logarithmic form
`log₂(3/2) * j + g < t - (log₂(27K) - 2)`. -/
theorem cash_log_iff (j g t : ℤ) :
    Real.logb 2 (3 / 2) * j + g < t - (Real.logb 2 (27 * (K : ℝ)) - 2)
      ↔ Cash j g t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : Real.log (27 * (K : ℝ) * (3 / 2 : ℝ) ^ j)
      = Real.log (27 * (K : ℝ)) + j * Real.log (3 / 2) := by
    rw [Real.log_mul (by unfold K; norm_num) (by positivity),
      Real.log_zpow (3 / 2 : ℝ) j]
  have hlog_pow : Real.log ((2 : ℝ) ^ (t + 2 - g))
      = ((t + 2 - g : ℤ) : ℝ) * Real.log 2 := Real.log_zpow (2 : ℝ) _
  have hKpos : (0 : ℝ) < 27 * (K : ℝ) * (3 / 2 : ℝ) ^ j := by
    have hK : (0 : ℝ) < 27 * (K : ℝ) := by unfold K; norm_num
    exact mul_pos hK (zpow_pos (by norm_num) j)
  unfold Cash Real.logb
  conv_rhs =>
    rw [← Real.log_lt_log_iff hKpos (by positivity), hlog_eq, hlog_pow]
  have e1 : (Real.log (3 / 2) / Real.log 2 * j + g) * Real.log 2
      = Real.log (3 / 2) * j + g * Real.log 2 := by
    field_simp <;> ring
  have e2 : ((t : ℝ) - (Real.log (27 * (K : ℝ)) / Real.log 2 - 2))
        * Real.log 2
      = t * Real.log 2 - Real.log (27 * (K : ℝ)) + 2 * Real.log 2 := by
    field_simp <;> ring
  constructor
  · intro h
    have h2 := mul_lt_mul_of_pos_right h hlog2
    rw [e1, e2] at h2
    push_cast
    linarith [h2]
  · intro h
    have h2 : (Real.log (3 / 2) / Real.log 2 * j + g) * Real.log 2
        < ((t : ℝ) - (Real.log (27 * (K : ℝ)) / Real.log 2 - 2))
          * Real.log 2 := by
      rw [e1, e2]
      push_cast at h
      linarith [h]
    exact lt_of_mul_lt_mul_right h2 (le_of_lt hlog2)

/-- Cash in cross-multiplied zpow form, valid for `j` of either sign:
`27K * 3^j < 2^(t+2-g+j)`. -/
theorem cash_zpow_iff (j g t : ℤ) :
    Cash j g t ↔ 27 * (K : ℝ) * (3 : ℝ) ^ j < (2 : ℝ) ^ (t + 2 - g + j) := by
  unfold Cash
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  constructor
  · intro h
    have h' := mul_lt_mul_of_pos_right h h2j
    rw [show (2 : ℝ) ^ (t + 2 - g) * (2 : ℝ) ^ j
        = (2 : ℝ) ^ (t + 2 - g + j) by
      rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]] at h'
    have heq : 27 * (K : ℝ) * (3 / 2 : ℝ) ^ j * (2 : ℝ) ^ j
        = 27 * (K : ℝ) * (3 : ℝ) ^ j := by
      rw [div_zpow]
      field_simp
    rwa [heq] at h'
  · intro h
    have h' : 27 * (K : ℝ) * (3 / 2 : ℝ) ^ j < (2 : ℝ) ^ (t + 2 - g) :=
      lt_of_mul_lt_mul_right (by
      rw [show (2 : ℝ) ^ (t + 2 - g) * (2 : ℝ) ^ j
          = (2 : ℝ) ^ (t + 2 - g + j) by
        rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]]
      have heq : 27 * (K : ℝ) * (3 / 2 : ℝ) ^ j * (2 : ℝ) ^ j
          = 27 * (K : ℝ) * (3 : ℝ) ^ j := by
        rw [div_zpow]
        field_simp
      rw [heq]
      exact h) (le_of_lt h2j)
    exact h'

/-- Cash is monotone decreasing in `j`: smaller `j` is easier. -/
theorem cash_mono {j1 j2 g t : ℤ} (h : j1 ≤ j2) (hc : Cash j2 g t) :
    Cash j1 g t := by
  unfold Cash at *
  have hpow : (3 / 2 : ℝ) ^ j1 ≤ (3 / 2 : ℝ) ^ j2 :=
    zpow_le_zpow_right₀ (by norm_num) h
  have hK : (0 : ℝ) < 27 * K := by unfold K; norm_num
  nlinarith [hc, hpow, hK, zpow_pos (show (0:ℝ) < 3 / 2 by norm_num) j1]

/-- Exact run cap `R(t,k) = max {v : 3^v < 2^(t+k) * (2 + 3^t)}`,
defined via `Nat.log`. -/
def runCap (t k : ℕ) : ℕ := Nat.log 3 (2 ^ (t + k) * (2 + 3 ^ t) - 1)

theorem runCap_spec (t k : ℕ) :
    3 ^ runCap t k < 2 ^ (t + k) * (2 + 3 ^ t)
      ∧ 2 ^ (t + k) * (2 + 3 ^ t) ≤ 3 ^ (runCap t k + 1) := by
  set X := 2 ^ (t + k) * (2 + 3 ^ t) with hX
  have hX2 : 2 ≤ X := by
    rw [hX]
    have h1 : 1 ≤ 2 ^ (t + k) := Nat.one_le_two_pow
    have h2 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by norm_num)
    nlinarith [h1, h2]
  unfold runCap
  rw [← hX]
  constructor
  · have h := Nat.pow_log_le_self 3 (show X - 1 ≠ 0 by omega)
    omega
  · have h := Nat.lt_pow_succ_log_self (show 1 < 3 by norm_num) (X - 1)
    omega

/-- A run length with `3^v < X` is at most the exact cap `R(t,k)`. -/
theorem run_le_cap {t k v : ℕ}
    (h : 3 ^ v < 2 ^ (t + k) * (2 + 3 ^ t)) : v ≤ runCap t k := by
  by_contra hcon
  push Not at hcon
  have h1 : 3 ^ (runCap t k + 1) ≤ 3 ^ v :=
    Nat.pow_le_pow_right (by norm_num) hcon
  have h2 := (runCap_spec t k).2
  omega

/-- Entry-margin identity: with `s_entry = -Jmax - 5`,
`margin = h + 2 - Jmax - sumR - s - 5` equals
`(h + 2 - sumR) - (s - s_entry)`. -/
theorem margin_identity (h Jmax sumR s : ℤ) :
    h + 2 - Jmax - sumR - s - 5
      = (h + 2 - sumR) - (s - (-Jmax - 5)) := by
  ring

/-- `Jmax` spacing: under the exact cash-max characterization,
`Jmax g - Jmax (g+1) ∈ {1, 2}`. -/
theorem jmax_spacing {Jmax : ℤ → ℤ} {g t : ℤ}
    (hcash : Cash (Jmax g) g t)
    (hnot : ¬ Cash (Jmax g + 1) g t)
    (hcash' : Cash (Jmax (g + 1)) (g + 1) t)
    (hmax' : ∀ j, Cash j (g + 1) t → j ≤ Jmax (g + 1)) :
    Jmax g - Jmax (g + 1) = 1 ∨ Jmax g - Jmax (g + 1) = 2 := by
  set J := Jmax g with hJ
  set J' := Jmax (g + 1) with hJ'
  -- `Cash J (g+1)` would imply `Cash (J+1) g`, contradiction.
  have hnotJ : ¬ Cash J (g + 1) t := by
    intro h
    apply hnot
    unfold Cash at *
    have e1 : (2 : ℝ) ^ (t + 2 - (g + 1)) = (2 : ℝ) ^ (t + 2 - g) / 2 := by
      rw [show t + 2 - (g + 1) = (t + 2 - g) - 1 by ring,
        zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
      norm_num
    have e2 : (3 / 2 : ℝ) ^ (J + 1) = (3 / 2) * (3 / 2 : ℝ) ^ J := by
      rw [zpow_add_one₀ (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      ring
    rw [e1] at h
    rw [e2]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (t + 2 - g) := by positivity
    nlinarith [h, hpos]
  -- Hence `J' < J` by maximality at `g+1` and monotonicity.
  have hlt : J' < J := by
    by_contra hcon
    push Not at hcon
    exact hnotJ (cash_mono hcon hcash')
  -- `Cash (J-2) (g+1)` holds, so `J - 2 ≤ J'`.
  have hcash2 : Cash (J - 2) (g + 1) t := by
    unfold Cash at *
    have e1 : (2 : ℝ) ^ (t + 2 - (g + 1)) = (2 : ℝ) ^ (t + 2 - g) / 2 := by
      rw [show t + 2 - (g + 1) = (t + 2 - g) - 1 by ring,
        zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
      norm_num
    have e2 : (3 / 2 : ℝ) ^ (J - 2) = (3 / 2 : ℝ) ^ J / (9 / 4) := by
      rw [zpow_sub₀ (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      norm_num
    rw [e1, e2]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (t + 2 - g) := by positivity
    have hK : (0 : ℝ) < 27 * (K : ℝ) * (3 / 2 : ℝ) ^ J := by
      unfold K; positivity
    nlinarith [hcash, hpos, hK]
  have hge : J - 2 ≤ J' := hmax' (J - 2) hcash2
  omega

/-- Window upper-endpoint form: positive margin for every feasible
`g < n` iff `s ≤ s_entry g + h + 1 - sumR g` for every feasible `g < n`,
where `margin g s = h + 2 - Jmax g - sumR g - s - 5` and
`s_entry g = -Jmax g - 5`. -/
theorem window_upper_iff {h s : ℤ} {Jmax sumR : ℤ → ℤ} {n : ℕ} :
    (∀ g : ℤ, 0 ≤ g → g < n → -Jmax g - 5 ≤ s →
        0 < h + 2 - Jmax g - sumR g - s - 5)
      ↔ ∀ g : ℤ, 0 ≤ g → g < n → -Jmax g - 5 ≤ s →
          s ≤ (-Jmax g - 5) + h + 1 - sumR g := by
  constructor <;> intro h g hg1 hg2 hg3 <;> have := h g hg1 hg2 hg3 <;>
    linarith

/-- `s_entry(0)` characterization: `s ≥ -Jmax 0 - 5` iff the exact
cross-multiplied inequality `27K < 2^(t-s-3) * 3^(s+5)` holds,
given the cash-max characterization at `g = 0`. -/
theorem s_entry_zero_iff {Jmax : ℤ → ℤ} {t s : ℤ}
    (hcash : Cash (Jmax 0) 0 t)
    (hmax : ∀ j, Cash j 0 t → j ≤ Jmax 0) :
    -Jmax 0 - 5 ≤ s
      ↔ 27 * (K : ℝ) < (2 : ℝ) ^ (t - s - 3) * (3 : ℝ) ^ (s + 5) := by
  have hfeas : -Jmax 0 - 5 ≤ s ↔ Cash (-(s + 5)) 0 t := by
    constructor
    · intro h
      exact cash_mono (by linarith [h]) hcash
    · intro h
      have := hmax (-(s + 5)) h
      linarith
  rw [hfeas, cash_zpow_iff]
  constructor
  · intro h
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (s + 5) := by positivity
    have h' := mul_lt_mul_of_pos_right h hpos
    have e1 : (3 : ℝ) ^ (-(s + 5)) * (3 : ℝ) ^ (s + 5) = 1 := by
      rw [← zpow_add₀ (by norm_num : (3:ℝ) ≠ 0)]
      simp
    have e2 : t + 2 - 0 + -(s + 5) = t - s - 3 := by ring
    rw [e2] at h'
    nlinarith [h', e1, hpos]
  · intro h
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (s + 5) := by positivity
    have h' : 27 * (K : ℝ) * (3 : ℝ) ^ (-(s + 5)) < (2 : ℝ) ^ (t + 2 - 0 + -(s + 5)) :=
      lt_of_mul_lt_mul_right (by
      have e1 : (3 : ℝ) ^ (-(s + 5)) * (3 : ℝ) ^ (s + 5) = 1 := by
        rw [← zpow_add₀ (by norm_num : (3:ℝ) ≠ 0)]
        simp
      have e2 : t + 2 - 0 + -(s + 5) = t - s - 3 := by ring
      rw [e2]
      nlinarith [h, e1, hpos]) (le_of_lt hpos)
    exact h'

end CollatzConjecture.ExactCashRunCap
