import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityExistsCPos3Case
import Collatz.Community.Ledger.ThrDExtremalityExistsCPosStrictCap
import Collatz.Community.Ledger.ThrDExtremalityExistsCPos3CaseInt
import Collatz.Community.Ledger.ThrDRatioIntegerBridge

/-! [lean-c] Stage 107 for lean-18a4a177c455: integer-hcase form of
stage100 strict cap. Ratio conditions in hcase replaced by exact
integer inequalities (stage105/106); conclusion identical to stage100
(existence sandwich + scaled term <73/288 + unscaled <73/2304).
Paper-side interface: no real ratio conditions to check. This does
not discharge hcase; extremality/Gamma NOT established. -/

namespace CollatzConjecture.ThrDExtremalityExistsCPosStrictCapInt

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityExistsCPos
open CollatzConjecture.ThrDExtremalityExistsCPos3Case
open CollatzConjecture.ThrDExtremalityExistsCPosStrictCap
open CollatzConjecture.ThrDExtremalityExistsCPos3CaseInt
open CollatzConjecture.ThrDRatioIntegerBridge

theorem cdea_le_max_sandwich_exists_c_pos_strict_cap_int (s delta r k : ℕ)
    {A0 eps corr z3 : ℝ} {D : ℕ}
    (hsr : s < r) (hrk : r ≤ k) (hrle : r ≤ 2 * s + delta)
    (hD : 3 ≤ D)
    (hcase :
      ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 ^ (k + s + delta + 1) < 3 ^ k ∧ 3 ^ k ≤ 3 * 2 ^ (k + s + delta))
      ∨ (2 ^ (k + s + delta + 3) < 3 ^ (k + 1) ∧ 3 ^ k ≤ 3 * 2 ^ (k + s + delta) ∧ 3 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) / 4 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 ^ (k + s + delta + 1) < 3 ^ k ∧ 3 ^ (k + 1) ≤ 2 ^ (k + s + delta + 3) ∧ 9 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) / 8 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96))  :
    (∃ c : ℝ, 0 < c ∧ (80 / 247) / 2 ^ D ≤ c ∧     betaA (r - s) (betaE s (betaD (k - s) c (betaC (s + delta) c 0)))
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
            ((5 / 2) / ((((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) * 2 ^ (D + 2)) - 9 / 4)) ≤ c)
      ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) < 73 / 288 ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) / 2 ^ D < 73 / 2304 := by
  apply cdea_le_max_sandwich_exists_c_pos_strict_cap s delta r k hsr hrk hrle hD
  rcases hcase with h | h | h
  · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      ratio_gt_two_of_int s delta k h.2.2.2.2.1,
      ratio_le_three_of_int s delta k h.2.2.2.2.2⟩
  · exact Or.inr (Or.inl ⟨(eight_thirds_lt_ratio_iff s delta k).mpr h.1,
      ratio_le_three_of_int s delta k h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨ratio_gt_two_of_int s delta k h.1,
      (ratio_le_eight_thirds_iff s delta k).mpr h.2.1,
      h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
end CollatzConjecture.ThrDExtremalityExistsCPosStrictCapInt
