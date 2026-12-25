import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityExistsCPosCase2Int
import Collatz.Community.Ledger.ThrDExtremalityExistsCPosCase34Int

/-! [lean-c] Stage 116 for lean-18a4a177c455: combined integer-hcase case2-or-case34 assembly from stages112+115; conclusion identical. Does not discharge hcase; extremality/Gamma NOT established. -/

namespace CollatzConjecture.ThrDExtremalityExistsCPosCase234Int

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityExistsCPosCase2Int
open CollatzConjecture.ThrDExtremalityExistsCPosCase34Int

theorem cdea_le_max_sandwich_exists_c_pos_case234_int (s delta r k : ℕ)
    {A0 eps corr z3 : ℝ} {D : ℕ}
    (hsr : s < r) (hrk : r ≤ k) (hrle : r ≤ 2 * s + delta)
    (hD : 3 ≤ D)
    (hcase : ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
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
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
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
  rcases hcase with h | h
  · exact cdea_le_max_sandwich_exists_c_pos_case2_int (A0 := A0) (eps := eps) (corr := corr) (z3 := z3) (D := D) s delta r k hsr hrk hrle hD h
  · exact cdea_le_max_sandwich_exists_c_pos_case34_int (A0 := A0) (eps := eps) (corr := corr) (z3 := z3) (D := D) s delta r k hsr hrk hrle hD h
end CollatzConjecture.ThrDExtremalityExistsCPosCase234Int
