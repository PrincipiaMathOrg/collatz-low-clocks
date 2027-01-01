import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityCountsZstar

/-! [lean-c] Stage 63 DRAFT do-not-submit seq-gated after stage
62 for lean-18a4a177c455: hVXU discharged from a <= s + delta and
hz1, since (3/2)^s (1/2)^a (3/2)^d >= (3/2)^(s+d) (1/2)^(s+delta)
= counts z > 2 > 1.  Remaining hypotheses: had, ha, hg, hale, hD,
hz1, hz2, hc, hcase.  Extremality NOT established. -/

namespace CollatzConjecture.ThrDExtremalityCountsVXU

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityCountsZstar

theorem cdea_le_max_sandwich_counts_vxu (s delta d a : ℕ) (c : ℝ)
    {A0 eps corr z3 : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hg : 1 ≤ s + delta)
    (hale : a ≤ s + delta)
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
  have hhalf : (1 / 2 : ℝ) ^ (s + delta) ≤ (1 / 2) ^ a := by
    obtain ⟨k, hk⟩ : ∃ k, s + delta = a + k := ⟨s + delta - a, by omega⟩
    rw [hk, pow_add]
    have hk1 : (1 / 2 : ℝ) ^ k ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) a]
  have hle : (3 / 2 : ℝ) ^ (s + d) * (1 / 2) ^ (s + delta)
      ≤ (3 / 2) ^ s * (1 / 2) ^ a * (3 / 2) ^ d := by
    calc (3 / 2 : ℝ) ^ (s + d) * (1 / 2) ^ (s + delta)
        = ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta) := by
          rw [pow_add]
      _ ≤ ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ a :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = (3 / 2) ^ s * (1 / 2) ^ a * (3 / 2) ^ d := by ring
  have hz' : (2 : ℝ) < (3 / 2) ^ (s + d) * (1 / 2) ^ (s + delta) := by
    have heq : (3 / 2 : ℝ) ^ (s + d) * (1 / 2) ^ (s + delta)
        = (3 / 2) ^ (s + d) / 2 ^ (s + delta) := by
      have h1 : (1 / 2 : ℝ) ^ (s + delta) = 1 / 2 ^ (s + delta) := by
        rw [div_pow, one_pow]
      rw [h1, mul_one_div]
    rw [heq]; exact hz1
  have hVXU : 1 < (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d := by
    linarith
  exact cdea_le_max_sandwich_counts_zstar s delta d a c had ha hg
    hVXU hD hz1 hz2 hc hcase
end CollatzConjecture.ThrDExtremalityCountsVXU
