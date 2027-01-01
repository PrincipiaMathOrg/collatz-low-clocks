import Mathlib
import Collatz.Community.Ledger.Fc012GapConcrete

/-! Fc012GapWitness stage16 prep DO-NOT-SUBMIT until sequencer15
completes (Fc012GapConcrete stage8 already landed). Witness form of
the stage8 gap-case bounds for lean-0f0d6887cae1 item (3): under an
explicit identification E 2 (2s) = gap and any one gap-case formula
with its suppliers, 5/8-4/V <= E 2 (2s) (weak EACD: 5/8-41/10/V).
Gap formulas, suppliers and identification are explicit hypotheses,
NOT established by this file. -/
namespace Fc012GapWitness

open Fc012GapConcrete

theorem witness_lower_of_deac {s : ℕ} (hs : 16 ≤ s) {xy gap : ℝ}
    (hxy : 4 * xy / (3 / 2 : ℝ) ^ s ≤ 2 / 100 / (3 / 2 : ℝ) ^ s)
    (hgap : 5 / 8
      - (1 / (3 / 2 : ℝ) ^ s
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
            + 1 / (3 / 2 : ℝ) ^ s)
        + 4 * xy / (3 / 2 : ℝ) ^ s) ≤ gap) 
    {E : ℕ → ℕ → ℝ} (hE : E 2 (2 * s) = gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ E 2 (2 * s) := by
  rw [hE]; exact deac_gap hs hxy hgap

theorem witness_lower_of_acde_r {s : ℕ} (hs : 16 ≤ s) {w gap : ℝ}
    (hw : -9 / 4 ≤ w)
    (hgap : 5 / 8
      - (3 / (3 / 2 : ℝ) ^ s
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
        - (1 / ((3 / 2 : ℝ) ^ s) ^ 2) * (w + 9 / 4)) ≤ gap) 
    {E : ℕ → ℕ → ℝ} (hE : E 2 (2 * s) = gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ E 2 (2 * s) := by
  rw [hE]; exact acde_r_gap hs hw hgap

theorem witness_lower_of_eacd {s : ℕ} (hs : 16 ≤ s) {A P B gap : ℝ}
    (hA : A ≤ 29 / 10 / (3 / 2 : ℝ) ^ s) (hP : 0 ≤ P)
    (hB : B ≤ 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4)))
    (hgap : 5 / 8
      - (1 / (3 / 2 : ℝ) ^ s + A
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
        + B - P
        - 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))) ≤ gap) 
    {E : ℕ → ℕ → ℝ} (hE : E 2 (2 * s) = gap) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ E 2 (2 * s) := by
  rw [hE]; exact eacd_gap hs hA hP hB hgap

theorem witness_lower_weak_of_eacd {s : ℕ} (hs : 16 ≤ s) {A P B gap : ℝ}
    (hA : A ≤ 3 / (3 / 2 : ℝ) ^ s) (hP : 0 ≤ P)
    (hB : B ≤ 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4)))
    (hgap : 5 / 8
      - (1 / (3 / 2 : ℝ) ^ s + A
        + (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
          * (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
        + B - P
        - 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))) ≤ gap) 
    {E : ℕ → ℕ → ℝ} (hE : E 2 (2 * s) = gap) :
    5 / 8 - 41 / 10 / (3 / 2 : ℝ) ^ s ≤ E 2 (2 * s) := by
  rw [hE]; exact eacd_gap_weak hs hA hP hB hgap

end Fc012GapWitness
