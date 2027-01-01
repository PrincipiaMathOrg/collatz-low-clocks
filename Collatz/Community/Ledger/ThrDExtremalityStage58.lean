import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityCounts

/-! Stage 58 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): discharge the hX, hY, hdenA and hdenM hypotheses of
ThrDExtremalityCounts.cdea_le_max_sandwich_counts under 1 ≤ a and
3 ≤ s + delta.  Remaining hypotheses (hdenL, hcA, hcase normalized
bounds, z/zstar relations, c lower bound) are NOT discharged;
extremality in part-goal parameters is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage58

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich
open CollatzConjecture.ThrDExtremalityCounts

theorem cdea_le_max_sandwich_counts_stage58 (s delta d a : ℕ) (c : ℝ)
    {AN A0 eps corr z z3 zstar W Wstar : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hsd : 3 ≤ s + delta)
    (hdenL : 0 < 2 * (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
      - (3 / 2) ^ s * (1 / 2) ^ a - 1)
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
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c := by
  have hX : (1 / 2 : ℝ) ^ a < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hY : (1 / 2 : ℝ) ^ (s + delta) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hV : (0 : ℝ) < (3 / 2) ^ s := by positivity
  have hU1 : (1 : ℝ) ≤ (3 / 2) ^ d := one_le_pow₀ (by norm_num)
  have hWpos : (0 : ℝ) < (3 / 2) ^ s * (3 / 2) ^ d := by positivity
  have hVW : (3 / 2 : ℝ) ^ s ≤ (3 / 2) ^ s * (3 / 2) ^ d :=
    le_mul_of_one_le_right hV.le hU1
  have hhalf : (1 / 2 : ℝ) ^ (s + delta) ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ (s + delta) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hsd
      _ = 1 / 8 := by norm_num
  have hzle2 : (3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta)
      ≤ ((3 / 2) ^ s * (3 / 2) ^ d) / 8 := by
    have h := mul_le_mul_of_nonneg_left hhalf hWpos.le
    linarith
  have hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d)
      - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s := by
    linarith
  have hP : (3 / 2 : ℝ) ≤ (3 / 2) ^ a := by
    calc (3 / 2 : ℝ) = (3 / 2) ^ 1 := by norm_num
      _ ≤ (3 / 2) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hPX : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a ≤ 3 / 4 := by
    have heq : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a = (3 / 4) ^ a := by
      rw [← mul_pow]; norm_num
    rw [heq]
    calc (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 3 / 4 := by norm_num
  have hXpos : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have hUP : (3 / 2 : ℝ) ^ a ≤ (3 / 2) ^ d :=
    pow_le_pow_right₀ (by norm_num) had
  have hcore : (3 / 2 : ℝ) ^ a - (1 / 2) ^ a
      < 2 * (3 / 2) ^ d * (1 - (1 / 2) ^ a) := by
    have h1 : (3 / 2 : ℝ) ^ a - (1 / 2) ^ a
        < 2 * (3 / 2) ^ a * (1 - (1 / 2) ^ a) := by
      have hexp : 2 * (3 / 2 : ℝ) ^ a * (1 - (1 / 2) ^ a)
          = 2 * (3 / 2) ^ a - 2 * ((3 / 2) ^ a * (1 / 2) ^ a) := by ring
      linarith
    have h2 : 2 * (3 / 2 : ℝ) ^ a * (1 - (1 / 2) ^ a)
        ≤ 2 * (3 / 2) ^ d * (1 - (1 / 2) ^ a) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith : (0:ℝ) ≤ 1 - (1/2)^a)
      linarith
    linarith
  have hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
      - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a) := by
    have hmul := mul_lt_mul_of_pos_left hcore hV
    have heq : (3 / 2 : ℝ) ^ s * (2 * (3 / 2) ^ d * (1 - (1 / 2) ^ a))
        = 2 * ((3 / 2) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a) := by ring
    linarith
  exact cdea_le_max_sandwich_counts s delta d a c had hX hY hdenA hdenM
    hdenL hW hWs hcA hD hz1 hz2 hzstar hzle hc hcase

#print axioms cdea_le_max_sandwich_counts_stage58
end CollatzConjecture.ThrDExtremalityStage58
