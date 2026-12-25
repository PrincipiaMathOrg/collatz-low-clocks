import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage12
open Fc012CorrectedStage12

/-! Fc012CorrectedStage13 for lean-b5a0e173fb47: sandwich assembly
at delta = 2, t = 2s. Upper: stage6 Epeak_le_Fr with
U = (3/2)^(2s+2) >= 3V/2, V = (3/2)^s, and the exact identity
5/8 - 1/V - Fr U V = (32UV - 45V^2 + 92V - 64)
  / (8V(8UV - 9V - 4)) >= 0 for U >= 3V/2, V >= 5.
Lower: stage12 witness. Hence for s >= 16,
5/8 - 4/V <= Epeak s 2 (2s) <= 5/8 - 1/V.
Equality hid is FALSE and not claimed; Gamma NOT established. -/
namespace Fc012CorrectedStage13

open Fc012CorrectedStage1 Fc012CorrectedStage3 Fc012CorrectedStage6
  Fc012CorrectedStage12

theorem Fr_le {U V : ℝ} (hV : 5 ≤ V) (hU : 3 * V / 2 ≤ U) :
    Fr U V ≤ 5 / 8 - 1 / V := by
  have hV0 : (0 : ℝ) < V := by linarith
  have hden : (0 : ℝ) < V * (8 * U * V - 9 * V - 4) := by
    have h1 : 3 * V / 2 * V ≤ U * V :=
      mul_le_mul_of_nonneg_right hU hV0.le
    nlinarith [h1, hV, sq_nonneg V]
  unfold Fr
  rw [div_le_iff₀ hden]
  have h1 : (0 : ℝ) ≤ (U - 3 * V / 2) * V :=
    mul_nonneg (by linarith) hV0.le
  have hVne : V ≠ 0 := ne_of_gt hV0
  have heq : (5 / 8 - 1 / V) * (V * (8 * U * V - 9 * V - 4))
      = (5 * V - 8) / 8 * (8 * U * V - 9 * V - 4) := by
    field_simp [hVne]
  rw [heq]
  nlinarith [h1, hV, sq_nonneg V, mul_pos hV0 hV0]

theorem Epeak_sandwich {s : ℕ} (hs : 16 ≤ s) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ Epeak s 2 (2 * s)
      ∧ Epeak s 2 (2 * s) ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s := by
  refine ⟨le_Epeak_witness hs, ?_⟩
  refine le_trans (Epeak_le_Fr (by omega) le_rfl) ?_
  apply Fr_le
  · calc (5 : ℝ) ≤ (3 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ s :=
        pow_le_pow_right₀ (by norm_num) (by omega)
  · calc 3 * (3 / 2 : ℝ) ^ s / 2 = (3 / 2 : ℝ) ^ (s + 1) := by
          rw [pow_succ]; ring
      _ ≤ (3 / 2 : ℝ) ^ (2 * s + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)

end Fc012CorrectedStage13
