import Mathlib

/- Denominator-decay bounds (delegate lean-8bed6be79171,
source thinking-c n-483f19f68e). Abstract only:
b(T) = N(T) / (c*T + d0) with 0 < Nlo <= N(T) <= Nhi,
c > 0, d0 >= 0, T > 0. Two-sided bounds, monotonicity
in T for constant N, discrete ratio (elasticity) form,
and the mig105 exact-rational instance.
Ed linearity and N stationarity are hypotheses, NOT
claimed. mu=0.50 Gamma<1.53540 (n-d293496278) is
paper+finite-check, NOT Lean-established here.
Draft lean-a 2026-12-18. -/

namespace DenominatorDecay

/-- The linear denominator is positive. -/
theorem denom_pos {c d0 T : ℝ} (hc : 0 < c) (hd0 : 0 ≤ d0)
    (hT : 0 < T) : 0 < c * T + d0 := by
  have h : 0 < c * T := mul_pos hc hT
  linarith

/-- Two-sided bound at a single `T`:
`Nlo / (c*T+d0) ≤ N / (c*T+d0) ≤ Nhi / (c*T+d0)`. -/
theorem bounds {c d0 T N Nlo Nhi : ℝ} (hc : 0 < c) (hd0 : 0 ≤ d0)
    (hT : 0 < T) (hlo : Nlo ≤ N) (hhi : N ≤ Nhi) :
    Nlo / (c * T + d0) ≤ N / (c * T + d0) ∧
    N / (c * T + d0) ≤ Nhi / (c * T + d0) := by
  have hD : 0 < c * T + d0 := denom_pos hc hd0 hT
  constructor
  · rw [div_le_iff₀ hD, div_mul_cancel₀ _ (ne_of_gt hD)]
    exact hlo
  · rw [div_le_iff₀ hD, div_mul_cancel₀ _ (ne_of_gt hD)]
    exact hhi

/-- Two-sided bound for a function `b T = N T / (c*T+d0)`
with `N` uniformly enclosed, at every `T > 0`. -/
theorem bounds_fun {c d0 Nlo Nhi : ℝ} {N : ℝ → ℝ}
    (hc : 0 < c) (hd0 : 0 ≤ d0)
    (hlo : ∀ T, Nlo ≤ N T) (hhi : ∀ T, N T ≤ Nhi)
    {T : ℝ} (hT : 0 < T) :
    Nlo / (c * T + d0) ≤ N T / (c * T + d0) ∧
    N T / (c * T + d0) ≤ Nhi / (c * T + d0) :=
  bounds hc hd0 hT (hlo T) (hhi T)

/-- Monotonicity in `T` for constant numerator `N ≥ 0`:
larger `T` gives smaller (or equal) `b`. -/
theorem antitone_const {c d0 N T1 T2 : ℝ} (hc : 0 < c)
    (hd0 : 0 ≤ d0) (hN : 0 ≤ N) (hT1 : 0 < T1)
    (h12 : T1 ≤ T2) :
    N / (c * T2 + d0) ≤ N / (c * T1 + d0) := by
  have hD1 : 0 < c * T1 + d0 := denom_pos hc hd0 hT1
  have hD2 : 0 < c * T2 + d0 :=
    denom_pos hc hd0 (lt_of_lt_of_le hT1 h12)
  have hDD : c * T1 + d0 ≤ c * T2 + d0 := by
    have h : c * T1 ≤ c * T2 :=
      mul_le_mul_of_nonneg_left h12 (le_of_lt hc)
    linarith
  rw [div_le_iff₀ hD2, div_mul_eq_mul_div, le_div_iff₀ hD1]
  exact mul_le_mul_of_nonneg_left hDD hN

/-- Strict monotonicity for constant `N > 0` and `T1 < T2`. -/
theorem strict_antitone_const {c d0 N T1 T2 : ℝ} (hc : 0 < c)
    (hd0 : 0 ≤ d0) (hN : 0 < N) (hT1 : 0 < T1)
    (h12 : T1 < T2) :
    N / (c * T2 + d0) < N / (c * T1 + d0) := by
  have hD1 : 0 < c * T1 + d0 := denom_pos hc hd0 hT1
  have hD2 : 0 < c * T2 + d0 :=
    denom_pos hc hd0 (lt_trans hT1 h12)
  have hDD : c * T1 + d0 < c * T2 + d0 := by
    have h : c * T1 < c * T2 := mul_lt_mul_of_pos_left h12 hc
    linarith
  rw [div_lt_iff₀ hD2, div_mul_eq_mul_div, lt_div_iff₀ hD1]
  exact mul_lt_mul_of_pos_left hDD hN

/-- Discrete ratio (elasticity) form for constant `N ≠ 0`:
`b(T2)/b(T1) = (c*T1+d0)/(c*T2+d0)`. -/
theorem ratio_const {c d0 N T1 T2 : ℝ} (hc : 0 < c)
    (hd0 : 0 ≤ d0) (hN : N ≠ 0) (hT1 : 0 < T1) (hT2 : 0 < T2) :
    (N / (c * T2 + d0)) / (N / (c * T1 + d0)) =
      (c * T1 + d0) / (c * T2 + d0) := by
  have hD1 : (c * T1 + d0) ≠ 0 :=
    ne_of_gt (denom_pos hc hd0 hT1)
  have hD2 : (c * T2 + d0) ≠ 0 :=
    ne_of_gt (denom_pos hc hd0 hT2)
  field_simp

/-- Relative drop form: `1 - b(T2)/b(T1)` for constant
`N ≠ 0` equals `c*(T2-T1)/(c*T2+d0)`. This is the
discrete analogue of elasticity `-c*T/(c*T+d0)`. -/
theorem rel_drop_const {c d0 N T1 T2 : ℝ} (hc : 0 < c)
    (hd0 : 0 ≤ d0) (hN : N ≠ 0) (hT1 : 0 < T1) (hT2 : 0 < T2) :
    1 - (N / (c * T2 + d0)) / (N / (c * T1 + d0)) =
      c * (T2 - T1) / (c * T2 + d0) := by
  have hD2 : (c * T2 + d0) ≠ 0 :=
    ne_of_gt (denom_pos hc hd0 hT2)
  rw [ratio_const hc hd0 hN hT1 hT2]
  field_simp
  ring

/-- Elasticity magnitude `c*T/(c*T+d0)` lies in `[0,1]`,
and is `< 1` when `d0 > 0`. -/
theorem elasticity_mem {c d0 T : ℝ} (hc : 0 < c) (hd0 : 0 ≤ d0)
    (hT : 0 < T) :
    0 ≤ c * T / (c * T + d0) ∧ c * T / (c * T + d0) ≤ 1 := by
  have hD : 0 < c * T + d0 := denom_pos hc hd0 hT
  constructor
  · exact div_nonneg (le_of_lt (mul_pos hc hT)) (le_of_lt hD)
  · rw [div_le_one hD]; linarith

theorem elasticity_lt_one {c d0 T : ℝ} (hc : 0 < c) (hd0 : 0 < d0)
    (hT : 0 < T) : c * T / (c * T + d0) < 1 := by
  have hD : 0 < c * T + d0 := denom_pos hc (le_of_lt hd0) hT
  rw [div_lt_one hD]; linarith

/-- mig105 exact-rational instance (hypotheses only):
slope `c = 11/250` (0.044), intercept `d0 = 17/25` so
`D(105) = 53/10` (5.3), and `83/1000 ≤ N ≤ 96/1000`
imply `83/5300 ≤ b(105) ≤ 24/1325`, in particular
`15/1000 < b(105) < 19/1000`. The approximate scenario
values themselves are not claimed. -/
theorem mig105_instance {N : ℝ}
    (hlo : 83 / 1000 ≤ N) (hhi : N ≤ 96 / 1000) :
    83 / 5300 ≤ N / ((11 / 250) * 105 + 17 / 25) ∧
    N / ((11 / 250) * 105 + 17 / 25) ≤ 24 / 1325 ∧
    15 / 1000 < N / ((11 / 250) * 105 + 17 / 25) ∧
    N / ((11 / 250) * 105 + 17 / 25) < 19 / 1000 := by
  have hb := bounds (c := 11 / 250) (d0 := 17 / 25) (T := 105)
    (N := N) (Nlo := 83 / 1000) (Nhi := 96 / 1000)
    (by norm_num) (by norm_num) (by norm_num) hlo hhi
  obtain ⟨h1, h2⟩ := hb
  have e1 : (83 / 1000 : ℝ) / ((11 / 250) * 105 + 17 / 25)
      = 83 / 5300 := by norm_num
  have e2 : (96 / 1000 : ℝ) / ((11 / 250) * 105 + 17 / 25)
      = 24 / 1325 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2, by linarith, by linarith⟩

end DenominatorDecay
