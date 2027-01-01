import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage69

/-! Stage 70 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): discharge the hypothesis zstar <= z in the general
stage 65 sandwich wrapper and the (3,1) stage 66 wrapper from the
lattice relation z = (3/2)^k * zstar (k an integer), with
2 < z, 2 < zstar <= 3, via stage 69 lattice_zstar_le.  This is the
general-(s,a) analogue of the (2,1) lattice discharge in stage 69.
Remaining: instantiating z, zstar and the lattice relation in
part-goal parameters, weakening the c hypothesis
(80/247)/2^D <= c to thr <= c outside (2,1), the hcase branches,
and extremality, which is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage70

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage65
open CollatzConjecture.ThrDExtremalityStage66
open CollatzConjecture.ThrDExtremalityStage69

theorem cdea_le_max_sandwich_counts_stage70 (s delta d a : ℕ) (c : ℝ)
    {z z3 zstar W Wstar corr : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hs : 2 ≤ s) (hsd : 3 ≤ s + delta)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hlat : ∃ k : ℤ, z = (3 / 2 : ℝ) ^ k * zstar)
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
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D  := by
  have hzle : zstar ≤ z := lattice_zstar_le hz1 hzstar hzstar3 hlat
  exact cdea_le_max_sandwich_counts_stage65 s delta d a c had ha hs hsd hd2 hD
    hdelta hzp hW hWs hz1 hz2 hzstar hzle hc hcase

theorem cdea_le_max_sandwich_counts_stage70_s3 (delta d : ℕ) (c : ℝ)
    {z zstar W Wstar : ℝ} {D : ℕ}
    (had : 1 ≤ d) (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ 1
      < ((3 / 2) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hlat : ∃ k : ℤ, z = (3 / 2 : ℝ) ^ k * zstar)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hzcase : (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))) :
    betaA 1 (betaE 3 (betaD d c (betaC (3 + delta) c 0)))
      ≤ max (betaE 3 (betaD d c (betaC (3 + delta) c (betaA 1 0))))
          (max (betaC (3 + delta) c (betaA 1 (betaE 3 (betaD d c 0))))
            (betaE (3 + 1) (betaD (d - 1) c
              (betaC (3 + delta + 1) c (betaA 0 0)))))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3)) ((2 * (3 / 2 : ℝ) ^ 3 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
            - 4 * (1 - (1 / 2) ^ 1))
          / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d) * (1 - (1 / 2) ^ 1)
            - (3 / 2) ^ 3 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1))) < c ∧ ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3)) < c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D  := by
  have hzle : zstar ≤ z := lattice_zstar_le hz1 hzstar hzstar3 hlat
  exact cdea_le_max_sandwich_counts_stage66_s3 delta d c had hd2 hD hdelta hzp
    hW hWs hz1 hz2 hzstar hzle hc hzcase

#print axioms cdea_le_max_sandwich_counts_stage70
#print axioms cdea_le_max_sandwich_counts_stage70_s3
end CollatzConjecture.ThrDExtremalityStage70
