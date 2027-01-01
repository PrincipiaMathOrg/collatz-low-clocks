import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage58

/-! Stage 59 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): discharge the hdenL hypothesis of stage 58 under the
paper conditions d >= 2 (t = d - a >= 1 with a >= 1) and
z_paper = W / 2^(s+delta) > 2^a, where W = (3/2)^s (3/2)^d.
Then X * W > 8 for X = (1/2)^a (using s + delta >= 3) and
V = (3/2)^s <= 4W/9 (using (3/2)^d >= 9/4), so the L-denominator
2 * V * X * (3/2)^d - V * X - 1 >= 14 * X * W / 9 - 1 > 0.
Remaining hypotheses (hcA, hcase normalized bounds, z/zstar
relations, c lower bound) are NOT discharged; extremality in
part-goal parameters is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage59

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich
open CollatzConjecture.ThrDExtremalityCounts
open CollatzConjecture.ThrDExtremalityStage58

theorem cdea_le_max_sandwich_counts_stage59 (s delta d a : ℕ) (c : ℝ)
    {AN A0 eps corr z z3 zstar W Wstar : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hsd : 3 ≤ s + delta)
    (hd2 : 2 ≤ d)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hcA : ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) = AN / 2 ^ D) (hD : 3 ≤ D)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcase :
      (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < z ∧ z ≤ 3)
      ∨ (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < z ∧ z ≤ 3)
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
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
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c  := by
  have hV : (0 : ℝ) < (3 / 2) ^ s := by positivity
  have hWpos : (0 : ℝ) < (3 / 2) ^ s * (3 / 2) ^ d := by positivity
  have hhalf : (1 / 2 : ℝ) ^ (s + delta) ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ (s + delta) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hsd
      _ = 1 / 8 := by norm_num
  have hzp8 : (2 : ℝ) ^ a < ((3 / 2) ^ s * (3 / 2) ^ d) / 8 := by
    have h := mul_le_mul_of_nonneg_left hhalf hWpos.le
    linarith
  have h8 : 8 * (2 : ℝ) ^ a < (3 / 2) ^ s * (3 / 2) ^ d := by linarith
  have hXpos : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have hXW : 8 < (1 / 2 : ℝ) ^ a * ((3 / 2) ^ s * (3 / 2) ^ d) := by
    have h := mul_lt_mul_of_pos_left h8 hXpos
    have hpow : (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ a = 1 := by
      rw [← mul_pow]; norm_num
    have heq : (1 / 2 : ℝ) ^ a * (8 * (2 : ℝ) ^ a) = 8 := by
      calc (1 / 2 : ℝ) ^ a * (8 * (2 : ℝ) ^ a)
          = 8 * ((1 / 2) ^ a * (2 : ℝ) ^ a) := by ring
        _ = 8 := by rw [hpow]; norm_num
    linarith
  have hU : (9 / 4 : ℝ) ≤ (3 / 2) ^ d := by
    calc (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
      _ ≤ (3 / 2) ^ d := pow_le_pow_right₀ (by norm_num) hd2
  have hVle : (3 / 2 : ℝ) ^ s ≤ 4 / 9 * ((3 / 2) ^ s * (3 / 2) ^ d) := by
    have h := mul_le_mul_of_nonneg_left hU hV.le
    linarith
  have hVX : (1 / 2 : ℝ) ^ a * (3 / 2) ^ s
      ≤ 4 / 9 * ((1 / 2) ^ a * ((3 / 2) ^ s * (3 / 2) ^ d)) := by
    have h := mul_le_mul_of_nonneg_left hVle hXpos.le
    linarith
  have hdenL : 0 < 2 * (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
      - (3 / 2) ^ s * (1 / 2) ^ a - 1 := by
    have heq1 : 2 * (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
        = 2 * ((1 / 2) ^ a * ((3 / 2) ^ s * (3 / 2) ^ d)) := by ring
    have heq2 : (3 / 2 : ℝ) ^ s * (1 / 2) ^ a
        = (1 / 2) ^ a * (3 / 2) ^ s := by ring
    linarith
  exact cdea_le_max_sandwich_counts_stage58 s delta d a c had ha hsd
    hdenL hW hWs hcA hD hz1 hz2 hzstar hzle hc hcase

#print axioms cdea_le_max_sandwich_counts_stage59
end CollatzConjecture.ThrDExtremalityStage59
