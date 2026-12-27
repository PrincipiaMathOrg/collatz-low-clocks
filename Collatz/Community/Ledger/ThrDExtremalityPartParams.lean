import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityCountsVXU

/-! [lean-c] Stage 64 DRAFT do-not-submit seq-gated after stage
63 for lean-18a4a177c455: part-goal count parameters r, k with
(r - s) = r - s and (k - s) = k - s substituted; had/ha/hale discharged by
omega from s < r, r <= k, r <= 2*s + delta.  Remaining
hypotheses: hsrk bounds, hg, hD, hz1, hz2, hc, hcase (in r,k
parameters).  Extremality NOT established. -/

namespace CollatzConjecture.ThrDExtremalityPartParams

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityCountsVXU

theorem cdea_le_max_sandwich_part_params (s delta r k : ℕ) (c : ℝ)
    {A0 eps corr z3 : ℝ} {D : ℕ}
    (hsr : s < r) (hrk : r ≤ k) (hrle : r ≤ 2 * s + delta)
    (hg : 1 ≤ s + delta)
    (hD : 3 ≤ D)
    (hz1 : 2 < ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta))) (hz2 : ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) ≤ 3)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcase :
      ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) ≤ 3)
      ∨ ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) ≤ 3)
      ∨ (8 / 3 < ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) ≤ 3 ∧ 3 * ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) / 4 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) ≤ 8 / 3 ∧ 9 * ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) / 8 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
    betaA (r - s) (betaE s (betaD (k - s) c (betaC (s + delta) c 0)))
      ≤ max (betaE s (betaD (k - s) c (betaC (s + delta) c (betaA (r - s) 0))))
          (max (betaC (s + delta) c (betaA (r - s) (betaE s (betaD (k - s) c 0))))
            (betaE (s + (r - s)) (betaD ((k - s) - (r - s)) c
              (betaC (s + delta + (r - s)) c (betaA 0 0)))))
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
        < min ((2 * ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) + 1 / 2) / (2 * (((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) * 2 ^ (D + 2)) - ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) - 9 / 4))
            ((5 / 2) / ((((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) * 2 ^ (D + 2)) - 9 / 4))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) + 1 / 2) / (2 * (((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) * 2 ^ (D + 2)) - ((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) - 9 / 4))
            ((5 / 2) / ((((3 / 2 : ℝ) ^ (s + (k - s)) / 2 ^ (s + delta)) * 2 ^ (D + 2)) - 9 / 4)) ≤ c := by
  exact cdea_le_max_sandwich_counts_vxu s delta (k - s) (r - s) c
    (by omega) (by omega) hg (by omega) hD hz1 hz2 hc hcase
end CollatzConjecture.ThrDExtremalityPartParams
