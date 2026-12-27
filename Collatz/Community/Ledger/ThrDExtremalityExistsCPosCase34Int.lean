import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityExistsCPosCase34
import Collatz.Community.Ledger.ThrDRatioIntegerBridge
import Collatz.Community.Ledger.ThrDExtremalityExistsCPos3CaseInt

/-! [lean-c] Stage 115 for lean-18a4a177c455: integer-hcase form of stage96 case34 (ratio conditions as exact integer inequalities, stage105 bridge); conclusion identical. Does not discharge hcase; extremality/Gamma NOT established. -/

namespace CollatzConjecture.ThrDExtremalityExistsCPosCase34Int

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityExistsCPosCase34
open CollatzConjecture.ThrDRatioIntegerBridge
open CollatzConjecture.ThrDExtremalityExistsCPos3CaseInt

theorem cdea_le_max_sandwich_exists_c_pos_case34_int (s delta r k : ℕ)
    {A0 eps corr z3 : ℝ} {D : ℕ}
    (hsr : s < r) (hrk : r ≤ k) (hrle : r ≤ 2 * s + delta)
    (hD : 3 ≤ D)
    (hcase :
      (2 ^ (k + s + delta + 3) < 3 ^ (k + 1) ∧ 3 ^ k ≤ 3 * 2 ^ (k + s + delta) ∧ 3 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) / 4 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 ^ (k + s + delta + 1) < 3 ^ k ∧ 3 ^ (k + 1) ≤ 2 ^ (k + s + delta + 3) ∧ 9 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) / 8 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96))  :
    ∃ c : ℝ, 0 < c ∧ (80 / 247) / 2 ^ D ≤ c ∧     betaA (r - s) (betaE s (betaD (k - s) c (betaC (s + delta) c 0)))
      ≤ max (betaE s (betaD (k - s) c (betaC (s + delta) c (betaA (r - s) 0))))
          (max (betaC (s + delta) c (betaA (r - s) (betaE s (betaD (k - s) c 0))))
            (betaE r (betaD (k - r) c
              (betaC (delta + r) c (betaA 0 0)))))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ((2 * (3 / 2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ (r - s) - (1 / 2) ^ (r - s))
            - 4 * (1 - (1 / 2) ^ (r - s)))
          / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s)) * (1 - (1 / 2) ^ (r - s))
            - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ (r - s) - (1 / 2) ^ (r - s)))) < c ∧ ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) < c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) + 1 / 2) / (2 * (((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) * 2 ^ (D + 2)) - ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) - 9 / 4))
            ((5 / 2) / ((((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) * 2 ^ (D + 2)) - 9 / 4))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) + 1 / 2) / (2 * (((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) * 2 ^ (D + 2)) - ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) - 9 / 4))
            ((5 / 2) / ((((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) * 2 ^ (D + 2)) - 9 / 4)) ≤ c := by
  apply cdea_le_max_sandwich_exists_c_pos_case34 (A0 := A0) (eps := eps) (corr := corr) (z3 := z3) (D := D) s delta r k hsr hrk hrle hD
  rcases hcase with h | h
  · exact Or.inl ⟨(eight_thirds_lt_ratio_iff s delta k).mpr h.1, ratio_le_three_of_int s delta k h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · exact Or.inr ⟨ratio_gt_two_of_int s delta k h.1, (ratio_le_eight_thirds_iff s delta k).mpr h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
end CollatzConjecture.ThrDExtremalityExistsCPosCase34Int
