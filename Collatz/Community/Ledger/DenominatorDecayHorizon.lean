import Mathlib
import Collatz.Community.Ledger.DenominatorDecay

/- Denominator-decay horizon companion (consumer: mig105
b105 denominator bounds feeding dm/mu105 delta estimate,
delegate lean-8bed6be79171). Abstract only: target
thresholds, doubling/k-fold ratio floors, mig105 exact
horizons. Ed linearity / N stationarity hypotheses only.
lean-a 2026-12-18, companion to landed DenominatorDecay 30ec83df. -/

namespace DenominatorDecayHorizon

open DenominatorDecay

/-- Target form: if `N ≤ Nhi` and the denominator has
grown enough that `Nhi ≤ target * (c*T+d0)`, then
`b(T) ≤ target`. -/
theorem le_target {c d0 T N Nhi target : ℝ} (hc : 0 < c)
    (hd0 : 0 ≤ d0) (hT : 0 < T) (hN : N ≤ Nhi)
    (h : Nhi ≤ target * (c * T + d0)) :
    N / (c * T + d0) ≤ target := by
  have hD : 0 < c * T + d0 := denom_pos hc hd0 hT
  rw [div_le_iff₀ hD]
  linarith

/-- Threshold form: `T ≥ (Nhi/target - d0)/c` (with
`target > 0`) suffices for `b(T) ≤ target` when
`N ≤ Nhi`. -/
theorem le_target_of_T_ge {c d0 T N Nhi target : ℝ} (hc : 0 < c)
    (hd0 : 0 ≤ d0) (hT : 0 < T) (ht : 0 < target)
    (hN : N ≤ Nhi)
    (h : (Nhi / target - d0) / c ≤ T) :
    N / (c * T + d0) ≤ target := by
  apply le_target hc hd0 hT hN
  have h1 : Nhi / target - d0 ≤ c * T := by
    rw [div_le_iff₀ hc] at h
    linarith [h]
  have h2 : Nhi / target ≤ c * T + d0 := by linarith
  rw [div_le_iff₀ ht] at h2
  linarith [h2]

/-- Doubling ratio floor: for constant `N ≠ 0`,
`1/2 ≤ b(2T)/b(T) ≤ 1` (when `T > 0`). -/
theorem doubling_ratio_mem {c d0 N T : ℝ} (hc : 0 < c)
    (hd0 : 0 ≤ d0) (hN : N ≠ 0) (hT : 0 < T) :
    1 / 2 ≤ (N / (c * (2 * T) + d0)) / (N / (c * T + d0)) ∧
    (N / (c * (2 * T) + d0)) / (N / (c * T + d0)) ≤ 1 := by
  rw [ratio_const hc hd0 hN hT (by linarith : (0:ℝ) < 2 * T)]
  have hD2 : 0 < c * (2 * T) + d0 :=
    denom_pos hc hd0 (by linarith)
  constructor
  · rw [le_div_iff₀ hD2]; nlinarith [mul_pos hc hT]
  · rw [div_le_one hD2]; nlinarith [mul_pos hc hT]

/-- `k`-fold ratio floor for `k ≥ 1`, constant `N ≠ 0`:
`1/k ≤ b(kT)/b(T) ≤ 1`. -/
theorem kfold_ratio_mem {c d0 N T k : ℝ} (hc : 0 < c)
    (hd0 : 0 ≤ d0) (hN : N ≠ 0) (hT : 0 < T) (hk : 1 ≤ k) :
    1 / k ≤ (N / (c * (k * T) + d0)) / (N / (c * T + d0)) ∧
    (N / (c * (k * T) + d0)) / (N / (c * T + d0)) ≤ 1 := by
  have hkpos : (0:ℝ) < k := by linarith
  rw [ratio_const hc hd0 hN hT (mul_pos hkpos hT)]
  have hDk : 0 < c * (k * T) + d0 :=
    denom_pos hc hd0 (mul_pos hkpos hT)
  constructor
  · rw [le_div_iff₀ hDk]
    have hd0k : d0 / k ≤ d0 := by
      rw [div_le_iff₀ hkpos]; nlinarith [hd0, hk]
    have e : 1 / k * (c * (k * T) + d0) = c * T + d0 / k := by
      field_simp
    rw [e]; linarith
  · rw [div_le_one hDk]
    nlinarith [mul_pos hc hT, hk]

/-- mig105 horizons (hypotheses only): slope `11/250`,
intercept `17/25`, `N ≤ 96/1000`. Then `T ≥ 121` gives
`b(T) ≤ 16/1000` and `T ≥ 130` gives `b(T) ≤ 15/1000`.
Also `83/1000 ≤ N` and `0 < T ≤ 105` give
`83/5300 ≤ b(T)` (denominator antitone). -/
theorem mig105_horizons {N T : ℝ} (hhi : N ≤ 96 / 1000)
    (hT : 121 ≤ T) :
    N / ((11 / 250) * T + 17 / 25) ≤ 16 / 1000 := by
  apply le_target (by norm_num) (by norm_num) (by linarith) hhi
  nlinarith

theorem mig105_horizon130 {N T : ℝ} (hhi : N ≤ 96 / 1000)
    (hT : 130 ≤ T) :
    N / ((11 / 250) * T + 17 / 25) ≤ 15 / 1000 := by
  apply le_target (by norm_num) (by norm_num) (by linarith) hhi
  nlinarith

theorem mig105_lower_persist {N T : ℝ} (hlo : 83 / 1000 ≤ N)
    (hT : 0 < T) (hT105 : T ≤ 105) :
    83 / 5300 ≤ N / ((11 / 250) * T + 17 / 25) := by
  have h1 : (83 / 1000 : ℝ) / ((11 / 250) * 105 + 17 / 25)
      ≤ (83 / 1000) / ((11 / 250) * T + 17 / 25) :=
    antitone_const (by norm_num) (by norm_num) (by norm_num)
      hT hT105
  have h2 : (83 / 1000 : ℝ) / ((11 / 250) * T + 17 / 25)
      ≤ N / ((11 / 250) * T + 17 / 25) :=
    (bounds (by norm_num) (by norm_num) hT hlo
      (le_refl N)).1
  have e1 : (83 / 1000 : ℝ) / ((11 / 250) * 105 + 17 / 25)
      = 83 / 5300 := by norm_num
  rw [e1] at h1
  linarith

end DenominatorDecayHorizon
