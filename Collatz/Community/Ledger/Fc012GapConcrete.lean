import Mathlib
import Collatz.Community.Ledger.Fc012Params
import Collatz.Community.Ledger.Fc012LowerConcrete

/-! Fc012GapConcrete stage8 prep DO-NOT-SUBMIT until Fc012LowerConcrete
stage7 lands. Gap lower bound 5/8 - 4/V from the stage7 concrete deficit
bounds for lean-0f0d6887cae1 item (3). The gap formulas themselves
(hgap hypotheses) and E_peak identification are explicit hypotheses,
NOT established. -/
namespace Fc012GapConcrete

open Fc012LowerDeficit Fc012LowerConcrete

theorem deac_gap {s : ℕ} (hs : 16 ≤ s) {xy gap : ℝ}
    (hxy : 4 * xy / (3 / 2 : ℝ) ^ s ≤ 2 / 100 / (3 / 2 : ℝ) ^ s)
    (hgap : 5 / 8
      - (1 / (3 / 2 : ℝ) ^ s
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
            + 1 / (3 / 2 : ℝ) ^ s)
        + 4 * xy / (3 / 2 : ℝ) ^ s) ≤ gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ gap :=
  gap_ge_of_deficit_le (by positivity) hgap (deac_concrete hs hxy)

theorem acde_r_gap {s : ℕ} (hs : 16 ≤ s) {w gap : ℝ}
    (hw : -9 / 4 ≤ w)
    (hgap : 5 / 8
      - (3 / (3 / 2 : ℝ) ^ s
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
        - (1 / ((3 / 2 : ℝ) ^ s) ^ 2) * (w + 9 / 4)) ≤ gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ gap :=
  gap_ge_of_deficit_le (by positivity) hgap (acde_r_concrete hs hw)

theorem eacd_gap {s : ℕ} (hs : 16 ≤ s) {A P B gap : ℝ}
    (hA : A ≤ 29 / 10 / (3 / 2 : ℝ) ^ s) (hP : 0 ≤ P)
    (hB : B ≤ 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4)))
    (hgap : 5 / 8
      - (1 / (3 / 2 : ℝ) ^ s + A
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
        + B - P
        - 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))) ≤ gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ gap :=
  gap_ge_of_deficit_le (by positivity) hgap (eacd_concrete hs hA hP hB)

theorem eacd_gap_weak {s : ℕ} (hs : 16 ≤ s) {A P B gap : ℝ}
    (hA : A ≤ 3 / (3 / 2 : ℝ) ^ s) (hP : 0 ≤ P)
    (hB : B ≤ 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4)))
    (hgap : 5 / 8
      - (1 / (3 / 2 : ℝ) ^ s + A
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
        + B - P
        - 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))) ≤ gap) :
    5 / 8 - 41 / 10 / (3 / 2 : ℝ) ^ s ≤ gap := by
  have h := eacd_concrete_weak hs hA hP hB
  linarith

theorem gap_bound_pos {s : ℕ} (hs : 16 ≤ s) :
    (0 : ℝ) < 5 / 8 - 4 / (3 / 2 : ℝ) ^ s := by
  have hV : (243 : ℝ) / 32 ≤ (3 / 2 : ℝ) ^ s := by
    have h : (3 / 2 : ℝ) ^ 5 ≤ (3 / 2 : ℝ) ^ s :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h ⊢
    linarith
  have hV0 : (0 : ℝ) < (3 / 2 : ℝ) ^ s := by positivity
  rw [sub_pos, div_lt_iff₀ hV0]
  nlinarith

end Fc012GapConcrete
