import Mathlib
import Collatz.Community.Ledger.MergingCoefficientAssembly

/-!
# Ratio-form instantiation of the merging coefficient assembly
(lean-d lane; notes `n-42ecd3a96d`, `n-7329de4b28`)

Bridge between the landed finite decomposition
(`OffsetJIdentity`: `J = ∑ F_i * Eoff_i + R`, ratio form
`MergingCoefficientAssembly.finite_ratio_bridge`) and the analytic
assembly (`merging_assembly`): with `a H i := F H i * Estd H i / W H`
the conclusion is stated directly as
`J H / W H - kappa H * C → 0`, i.e. `J_H / W_H = kappa_H * C + o(1)`.
All analytic inputs (equal-horizon limit `C`, summable domination,
`eps` vanishing, remainder `R H / W H → 0`) remain explicit
hypotheses; nothing about `S`, `StepOnS`, callbacks or ChartAsk is
claimed.
-/

namespace MergingRatioBridge

open Filter Topology

/-- Ratio form: `J H / W H - kappa H * C → 0` from
`J H = (∑' i, F H i * Estd H i * (kappa H + eps H i)) + R H`,
`∑' i, F H i * Estd H i / W H → C`, summable domination of the
ratio terms, bounded pointwise-vanishing `eps`, bounded phase
factor `kappa`, and `R H / W H → 0`. -/
theorem ratio_assembly {ι : Type*}
    (F Estd eps : ℕ → ι → ℝ) (kappa R W : ℕ → ℝ) (C : ℝ)
    (g : ι → ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (J : ℕ → ℝ)
    (hJ : ∀ H, J H
      = (∑' i, F H i * Estd H i * (kappa H + eps H i)) + R H)
    (ha_sum : Tendsto (fun H => ∑' i, F H i * Estd H i / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H i, |F H i * Estd H i / W H| ≤ g i)
    (hg : Summable g)
    (heps_bound : ∀ H i, |eps H i| ≤ M)
    (heps_lim : ∀ i, Tendsto (fun H => eps H i) atTop (𝓝 0))
    (hkappa : ∀ H, |kappa H| ≤ K)
    (hr : Tendsto (fun H => R H / W H) atTop (𝓝 0)) :
    Tendsto (fun H => J H / W H - kappa H * C) atTop (𝓝 0) := by
  apply MergingCoefficientAssembly.merging_assembly
    (fun H i => F H i * Estd H i / W H) eps kappa
    (fun H => R H / W H) C g M K hM hK (fun H => J H / W H)
    _ ha_sum ha_bound hg heps_bound heps_lim hkappa hr
  intro H
  rw [hJ H, add_div, ← tsum_div_const]
  congr 1
  apply tsum_congr
  intro i
  ring

end MergingRatioBridge
