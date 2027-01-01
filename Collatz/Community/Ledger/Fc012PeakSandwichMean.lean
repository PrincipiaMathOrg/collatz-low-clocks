import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichTail

/-! Fc012PeakSandwichMean for lean-a33ef7ca9f78: window-mean and
Cesaro packaging of the landed Tail bound. Conditional on the
Stage1 Epeak definition; Gamma and concrete E_peak identification
NOT established. Collatz not proved. -/
namespace Fc012PeakSandwichMean

open Fc012CorrectedStage1 Filter Topology

theorem window_mean_gap_le {N k : ℕ} (hN : 16 ≤ N) (hk : 0 < k) :
    (∑ s ∈ Finset.Ico N (N + k), ((5 / 8 : ℝ) - Epeak s 2 (2 * s))) / k
      ≤ 12 * (2 / 3 : ℝ) ^ N / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Fc012PeakSandwichTail.tail_gap_le' hN k
  have h2 := mul_le_mul_of_nonneg_right h
    (inv_nonneg.mpr (le_of_lt hkR))
  simpa [div_eq_mul_inv] using h2

theorem window_sum_Epeak_eq (N k : ℕ) :
    ∑ s ∈ Finset.Ico N (N + k), Epeak s 2 (2 * s)
      = k * (5 / 8 : ℝ)
        - ∑ s ∈ Finset.Ico N (N + k), ((5 / 8 : ℝ) - Epeak s 2 (2 * s)) := by
  have hcard : (Finset.Ico N (N + k)).card = k := by
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  calc ∑ s ∈ Finset.Ico N (N + k), Epeak s 2 (2 * s)
      = ∑ s ∈ Finset.Ico N (N + k),
          ((5 / 8 : ℝ) - ((5 / 8 : ℝ) - Epeak s 2 (2 * s))) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = (∑ _s ∈ Finset.Ico N (N + k), (5 / 8 : ℝ))
          - ∑ s ∈ Finset.Ico N (N + k),
              ((5 / 8 : ℝ) - Epeak s 2 (2 * s)) :=
        Finset.sum_sub_distrib _ _
    _ = k * (5 / 8 : ℝ)
          - ∑ s ∈ Finset.Ico N (N + k),
              ((5 / 8 : ℝ) - Epeak s 2 (2 * s)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

theorem window_mean_Epeak {N k : ℕ} (hN : 16 ≤ N) (hk : 0 < k) :
    (5 / 8 : ℝ) - 12 * (2 / 3 : ℝ) ^ N / k
        ≤ (∑ s ∈ Finset.Ico N (N + k), Epeak s 2 (2 * s)) / k
      ∧ (∑ s ∈ Finset.Ico N (N + k), Epeak s 2 (2 * s)) / k ≤ 5 / 8 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hgapnn : 0 ≤ ∑ s ∈ Finset.Ico N (N + k),
      ((5 / 8 : ℝ) - Epeak s 2 (2 * s)) := by
    apply Finset.sum_nonneg
    intro s hs
    have hsN : N ≤ s := (Finset.mem_Ico.mp hs).1
    exact (Fc012PeakSandwichTail.gap_nonneg_le (le_trans hN hsN)).1
  have hmean : (∑ s ∈ Finset.Ico N (N + k), Epeak s 2 (2 * s)) / k
      = 5 / 8 - (∑ s ∈ Finset.Ico N (N + k),
          ((5 / 8 : ℝ) - Epeak s 2 (2 * s))) / k := by
    rw [window_sum_Epeak_eq]
    field_simp
  have hle := window_mean_gap_le hN hk
  have hnn : 0 ≤ (∑ s ∈ Finset.Ico N (N + k),
      ((5 / 8 : ℝ) - Epeak s 2 (2 * s))) / k :=
    div_nonneg hgapnn (le_of_lt hkR)
  rw [hmean]
  constructor <;> linarith

theorem window_mean_numeric {k : ℕ} (hk : 0 < k) :
    (5 / 8 : ℝ) - 1 / (50 * k)
        < (∑ s ∈ Finset.Ico 16 (16 + k), Epeak s 2 (2 * s)) / k
      ∧ (∑ s ∈ Finset.Ico 16 (16 + k), Epeak s 2 (2 * s)) / k ≤ 5 / 8 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hmean : (∑ s ∈ Finset.Ico 16 (16 + k), Epeak s 2 (2 * s)) / k
      = 5 / 8 - (∑ s ∈ Finset.Ico 16 (16 + k),
          ((5 / 8 : ℝ) - Epeak s 2 (2 * s))) / k := by
    rw [window_sum_Epeak_eq]
    field_simp
  have hlt : (∑ s ∈ Finset.Ico 16 (16 + k),
        ((5 / 8 : ℝ) - Epeak s 2 (2 * s))) / k < 1 / (50 * k) := by
    have h0 := Fc012PeakSandwichTail.tail_gap_numeric k
    have h2 := mul_lt_mul_of_pos_right h0 (inv_pos.mpr hkR)
    have h : (∑ s ∈ Finset.Ico 16 (16 + k),
          ((5 / 8 : ℝ) - Epeak s 2 (2 * s))) / k < (1 / 50 : ℝ) / k := by
      simpa [div_eq_mul_inv] using h2
    have heq : (1 / 50 : ℝ) / k = 1 / (50 * k) := by
      rw [div_div]
    rwa [heq] at h
  refine ⟨by rw [hmean]; linarith, (window_mean_Epeak (le_refl 16) hk).2⟩

theorem cesaro_tendsto_five_eighths :
    Tendsto (fun k : ℕ =>
        (∑ s ∈ Finset.Ico 16 (16 + k), Epeak s 2 (2 * s)) / k)
      atTop (nhds (5 / 8 : ℝ)) := by
  have hgapT : Tendsto (fun k : ℕ =>
        (∑ s ∈ Finset.Ico 16 (16 + k),
          ((5 / 8 : ℝ) - Epeak s 2 (2 * s))) / k)
      atTop (nhds 0) := by
    refine squeeze_zero' (g := fun k : ℕ => 12 * (2 / 3 : ℝ) ^ 16 / k)
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hkR : (0 : ℝ) ≤ k := by positivity
      apply div_nonneg _ hkR
      apply Finset.sum_nonneg
      intro s hs
      have hs16 : 16 ≤ s := (Finset.mem_Ico.mp hs).1
      exact (Fc012PeakSandwichTail.gap_nonneg_le hs16).1
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact window_mean_gap_le (le_refl 16) hk
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => (5 / 8 : ℝ)
        - (∑ s ∈ Finset.Ico 16 (16 + k),
            ((5 / 8 : ℝ) - Epeak s 2 (2 * s))) / k)
      atTop (nhds ((5 / 8 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hgapT
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
  rw [window_sum_Epeak_eq]
  field_simp

end Fc012PeakSandwichMean
