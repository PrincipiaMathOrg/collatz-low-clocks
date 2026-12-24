import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityPartParamsR

/-! [lean-c] Stage 68 DRAFT do-not-submit seq-gated after stage 66 for lean-18a4a177c455: strict mins<c projection of stage66. Hypotheses unchanged. Extremality NOT established. -/

namespace CollatzConjecture.ThrDExtremalityMinsOnly

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityPartParamsR

theorem mins_lt_c_part_params (s delta r k : ℕ) (c : ℝ)
    {A0 eps corr z3 : ℝ} {D : ℕ}
    (hsr : s < r) (hrk : r ≤ k) (hrle : r ≤ 2 * s + delta)
    (hg : 1 ≤ s + delta)
    (hD : 3 ≤ D)
    (hz1 : 2 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta))) (hz2 : ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 3)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcase :
      ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 3)
      ∨ ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 3)
      ∨ (8 / 3 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 3 ∧ 3 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) / 4 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 8 / 3 ∧ 9 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) / 8 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
min ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ((2 * (3 / 2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ (r - s) - (1 / 2) ^ (r - s))
            - 4 * (1 - (1 / 2) ^ (r - s)))
          / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s)) * (1 - (1 / 2) ^ (r - s))
            - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ (r - s) - (1 / 2) ^ (r - s)))) < c ∧ ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) < c := by
  exact ⟨(cdea_le_max_sandwich_part_params_r s delta r k c hsr hrk hrle hg hD hz1 hz2 hc hcase).2.1, (cdea_le_max_sandwich_part_params_r s delta r k c hsr hrk hrle hg hD hz1 hz2 hc hcase).2.2.1⟩
end CollatzConjecture.ThrDExtremalityMinsOnly
