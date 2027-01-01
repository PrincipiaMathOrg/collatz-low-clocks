import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage64

/-! Stage 65 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): the threshold
thr = min ((2z*+1/2)/(2W*-z*-9/4)) ((5/2)/(W*-9/4)),
W* = z* * 2^(D+2), 2 < z* <= 3, D >= 3, satisfies
(5/24)/2^D < thr <= (16/55)/2^D.
The upper constant is the boundary value of the first branch at
z* = 2, D = 3; the stage 57-64 hypothesis (80/247)/2^D <= c is
the boundary value of the second branch at z* = 2, D = 3, hence
strictly stronger than thr <= c since 16/55 < 80/247.  The wrapper
adds the threshold upper bound to the stage 64 conclusion.
Still remaining: discharging the z-correlation branches for the
exceptional cases s = 2 and (s,a) = (3,1), the z/zstar relations,
and weakening the c hypothesis inside the core stages.
Extremality in part-goal parameters is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage65

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich
open CollatzConjecture.ThrDExtremalityCounts
open CollatzConjecture.ThrDExtremalityStage59
open CollatzConjecture.ThrDExtremalityStage60
open CollatzConjecture.ThrDExtremalityStage61
open CollatzConjecture.ThrDExtremalityStage62
open CollatzConjecture.ThrDExtremalityStage63
open CollatzConjecture.ThrDExtremalityStage64

theorem thr_bounds (D : ℕ) (z W : ℝ)
    (hD : 3 ≤ D) (hW : W = z * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) :
    (5 / 24) / 2 ^ D
      < min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4))
    ∧ min ((2 * z + 1 / 2) / (2 * W - z - 9 / 4))
          ((5 / 2) / (W - 9 / 4))
      ≤ (16 / 55) / 2 ^ D := by
  set q : ℝ := 2 ^ D with hqdef
  have hq : 8 ≤ q := by
    rw [hqdef]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  have hqpos : 0 < q := by linarith
  have hW' : W = 4 * z * q := by
    rw [hW, hqdef, pow_add]
    ring
  have hdenA : 0 < 2 * W - z - 9 / 4 := by
    rw [hW']
    nlinarith [hz1, hq, mul_nonneg (by linarith : (0:ℝ) ≤ z - 2)
      (by linarith : (0:ℝ) ≤ q - 8)]
  have hdenB : 0 < W - 9 / 4 := by
    rw [hW']
    nlinarith [hz1, hq, mul_nonneg (by linarith : (0:ℝ) ≤ z - 2)
      (by linarith : (0:ℝ) ≤ q - 8)]
  have hAup : (2 * z + 1 / 2) / (2 * W - z - 9 / 4)
      ≤ (16 / 55) / q := by
    rw [div_le_div_iff₀ hdenA hqpos]
    rw [hW']
    nlinarith [hz1, hz2, hq,
      mul_nonneg (by linarith : (0:ℝ) ≤ z - 2)
        (by linarith : (0:ℝ) ≤ q - 8),
      mul_pos (by linarith : (0:ℝ) < z - 2) hqpos]
  have hAlow : (5 / 24) / q
      < (2 * z + 1 / 2) / (2 * W - z - 9 / 4) := by
    rw [div_lt_div_iff₀ hqpos hdenA]
    rw [hW']
    nlinarith [hz1, hz2, hq,
      mul_pos (by linarith : (0:ℝ) < 3 - z + 1) hqpos,
      mul_nonneg (by linarith : (0:ℝ) ≤ 3 - z)
        (by linarith : (0:ℝ) ≤ q - 8)]
  have hBlow : (5 / 24) / q < (5 / 2) / (W - 9 / 4) := by
    rw [div_lt_div_iff₀ hqpos hdenB]
    rw [hW']
    nlinarith [hz1, hz2, hq,
      mul_nonneg (by linarith : (0:ℝ) ≤ 3 - z)
        (by linarith : (0:ℝ) ≤ q - 8)]
  constructor
  · exact lt_min hAlow hBlow
  · exact le_trans (min_le_left _ _) hAup

theorem cdea_le_max_sandwich_counts_stage65 (s delta d a : ℕ) (c : ℝ)
    {z z3 zstar W Wstar corr : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hs : 2 ≤ s) (hsd : 3 ≤ s + delta)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcase :
      (2 < z ∧ z ≤ 3 ∧ ¬ (s = 2 ∨ (s = 3 ∧ a = 1)))
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ z3
        ∧ (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ z3
        ∧ (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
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
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D := by
  have h64 := cdea_le_max_sandwich_counts_stage64 s delta d a c
    had ha hs hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc hcase
  have hthr := (thr_bounds D zstar Wstar hD hWs hzstar
    (le_trans hzle hz2)).2
  exact ⟨h64.1, h64.2.1, h64.2.2.1, h64.2.2.2.1, h64.2.2.2.2, hthr⟩

#print axioms thr_bounds
#print axioms cdea_le_max_sandwich_counts_stage65
end CollatzConjecture.ThrDExtremalityStage65
