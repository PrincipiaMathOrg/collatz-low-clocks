import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityCountsHyps

/-! [lean-c] Stage 62 DRAFT do-not-submit seq-gated after stage
61 for lean-18a4a177c455: star value instantiated to the counts
value (3/2)^(s+d)/2^(s+delta) and its W to that times 2^(D+2),
discharging the W relation (rfl), star lower bound (= hz1) and
star <= counts value (le_refl).  Remaining hypotheses: had, ha,
hg, hVXU, hD, hz1, hz2, hc, hcase.  Extremality NOT established. -/

namespace CollatzConjecture.ThrDExtremalityCountsZstar

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityCountsHyps

theorem cdea_le_max_sandwich_counts_zstar (s delta d a : ℕ) (c : ℝ)
    {A0 eps corr z3 : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hg : 1 ≤ s + delta)
    (hVXU : 1 < (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d)
    (hD : 3 ≤ D)
    (hz1 : 2 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta))) (hz2 : ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 3)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcase :
      ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 3)
      ∨ ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 3)
      ∨ (8 / 3 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 3 ∧ 3 * ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) / 4 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 8 / 3 ∧ 9 * ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) / 8 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
    betaA a (betaE s (betaD d c (betaC (s + delta) c 0)))
      ≤ max (betaE s (betaD d c (betaC (s + delta) c (betaA a 0))))
          (max (betaC (s + delta) c (betaA a (betaE s (betaD d c 0))))
            (betaE (s + a) (betaD (d - a) c
              (betaC (s + delta + a) c (betaA 0 0)))))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ((2 * (3 / 2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
            - 4 * (1 - (1 / 2) ^ a))
          / (2 * ((3 / 2) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
            - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))) < c ∧ ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) < c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) + 1 / 2) / (2 * (((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) * 2 ^ (D + 2)) - ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) - 9 / 4))
            ((5 / 2) / ((((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) * 2 ^ (D + 2)) - 9 / 4))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) + 1 / 2) / (2 * (((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) * 2 ^ (D + 2)) - ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) - 9 / 4))
            ((5 / 2) / ((((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) * 2 ^ (D + 2)) - 9 / 4)) ≤ c := by
  exact cdea_le_max_sandwich_counts_hyps (zstar := ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)))
    (Wstar := (((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) * 2 ^ (D + 2))) s delta d a c had ha hg hVXU rfl hD hz1 hz2 hz1
    (le_refl _) hc hcase
end CollatzConjecture.ThrDExtremalityCountsZstar
