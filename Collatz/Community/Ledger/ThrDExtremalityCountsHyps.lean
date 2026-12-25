import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityCountsZ
import Collatz.Community.Ledger.ThrDCountsHyps
import Collatz.Community.Ledger.ThrDDenHyps

/-! [lean-c] Stage 61 DRAFT do-not-submit seq-gated after stages
58-60 for lean-18a4a177c455: counts assembly with hX, hY and
all three denominator positivities discharged (stages 59-60)
from a >= 1, s + delta >= 1, a <= d, and VXU > 1
(V=(3/2)^s, X=(1/2)^a, U=(3/2)^d; paper has XW > 8).
Remaining hypotheses: had, ha, hg, hVXU, hWs, hD, z-range,
zstar relations, hc, hcase.  Extremality NOT established. -/

namespace CollatzConjecture.ThrDExtremalityCountsHyps

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityCountsZ
open CollatzConjecture.ThrDCountsHyps
open CollatzConjecture.ThrDDenHyps

theorem cdea_le_max_sandwich_counts_hyps (s delta d a : ℕ) (c : ℝ)
    {A0 eps corr z3 zstar Wstar : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hg : 1 ≤ s + delta)
    (hVXU : 1 < (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d)
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hD : 3 ≤ D)
    (hz1 : 2 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta))) (hz2 : ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)))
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
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c := by
  have hP : (3 / 2 : ℝ) ≤ (3 / 2) ^ a := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) ha
    simpa using h
  have hPX : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a ≤ 3 / 4 := by
    rw [← mul_pow]
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ]
    have h : (3 / 2 * (1 / 2) : ℝ) ^ k ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [pow_pos (show (0 : ℝ) < 3 / 2 * (1 / 2) by norm_num) k]
  exact cdea_le_max_sandwich_counts_z s delta d a c had
    (half_pow_lt_one ha) (half_pow_lt_one hg)
    (denA_pos hg)
    (denM_pos_of (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) had)
      hP (by positivity) (half_pow_le_half ha) hPX)
    (denL_pos_of (by positivity) (by positivity)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)) hVXU)
    hWs hD hz1 hz2 hzstar hzle hc hcase
end CollatzConjecture.ThrDExtremalityCountsHyps
