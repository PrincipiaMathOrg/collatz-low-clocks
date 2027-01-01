import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichConsumer

/-! Fc012PeakSandwichEpsN for lean-5e5197029603: epsilon-N and
eventually forms of the landed Consumer packaging. Conditional on
the Stage1 Epeak definition; Gamma and concrete E_peak
identification NOT established. Collatz not proved. -/
namespace Fc012PeakSandwichEpsN

open Fc012CorrectedStage1 Filter Topology

theorem Epeak_eps_N {eps : ℝ} (heps : 0 < eps) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → |Epeak s 2 (2 * s) - 5 / 8| < eps := by
  have h := Fc012PeakSandwichConsumer.Epeak_tendsto_five_eighths
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h eps heps
  refine ⟨N, fun s hs => ?_⟩
  have hd := hN s hs
  rwa [Real.dist_eq] at hd

theorem Epeak_eventually_enclosure :
    ∀ᶠ s : ℕ in atTop,
      (61 / 100 : ℝ) ≤ Epeak s 2 (2 * s)
        ∧ Epeak s 2 (2 * s) ≤ 5 / 8
        ∧ (5 / 8 : ℝ) - Epeak s 2 (2 * s) ≤ 1 / 100 := by
  filter_upwards [eventually_ge_atTop 16] with s hs
  exact Fc012PeakSandwichConsumer.numeric_enclosure hs

end Fc012PeakSandwichEpsN
