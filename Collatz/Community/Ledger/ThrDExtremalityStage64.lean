import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage63

/-! Stage 64 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): the exceptional cases s = 2 (any a) and s = 3, a = 1
fail stage 60 case (ii), since A0 = (2^a + (3/2)^s - 2) / 2^(s+a)
equals 1/4 + 1/2^(a+4) > 1/4 for s = 2 and 27/128 for (3,1), both
> 43/256.  Hence those cases can only enter through the
z-correlation branches (iii)/(iv).  With that explicit restriction
on the plain z-range branch, the stage 63 wrapper extends to all
s >= 2, a >= 1.  Still remaining: discharging the z-correlation
branches for the exceptional cases, z/zstar relations and the c
lower bound.  Extremality in part-goal parameters is NOT
established. -/

namespace CollatzConjecture.ThrDExtremalityStage64

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich
open CollatzConjecture.ThrDExtremalityCounts
open CollatzConjecture.ThrDExtremalityStage59
open CollatzConjecture.ThrDExtremalityStage60
open CollatzConjecture.ThrDExtremalityStage61
open CollatzConjecture.ThrDExtremalityStage62
open CollatzConjecture.ThrDExtremalityStage63

theorem a0_exceptional_gt (s a : ℕ)
    (hexc : s = 2 ∨ (s = 3 ∧ a = 1)) :
    43 / 256 < ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) := by
  rcases hexc with rfl | ⟨rfl, rfl⟩
  · have hpow : (0 : ℝ) < 2 ^ a := by positivity
    have hsplit : (2 : ℝ) ^ (2 + a) = 4 * 2 ^ a := by
      rw [pow_add]; norm_num
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (2 + a))]
    rw [hsplit]
    norm_num
    linarith
  · norm_num

theorem cdea_le_max_sandwich_counts_stage64 (s delta d a : ℕ) (c : ℝ)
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
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c  := by
  rcases hcase with h | h | h
  · -- plain z-range branch: exceptions excluded, so stage63 applies
    have hexc := h.2.2
    push Not at hexc
    have hs3 : 3 ≤ s := by omega
    have hsmall : 6 ≤ s ∨ s = 5 ∨ s = 4 ∨ (s = 3 ∧ 2 ≤ a) := by
      by_cases h6 : 6 ≤ s
      · exact Or.inl h6
      · interval_cases s
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
    exact @cdea_le_max_sandwich_counts_stage63 s delta d a c z z3 zstar W Wstar corr D had ha hs3
      hsmall hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc
      (Or.inl ⟨h.1, h.2.1⟩)
  · exact cdea_le_max_sandwich_counts_stage60 _ _ _ _ _ had ha hs
      hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc
      (Or.inr (Or.inr (Or.inl h)))
  · exact cdea_le_max_sandwich_counts_stage60 _ _ _ _ _ had ha hs
      hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc
      (Or.inr (Or.inr (Or.inr h)))

#print axioms a0_exceptional_gt
#print axioms cdea_le_max_sandwich_counts_stage64
end CollatzConjecture.ThrDExtremalityStage64
