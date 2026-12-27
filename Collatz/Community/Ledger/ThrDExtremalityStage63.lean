import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage62

/-! Stage 63 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): the remaining small cases (s = 3, a = 2 or 3) and
(s = 4, a = 1) satisfy stage 60 case (ii), A0 <= 43/256 and
eps <= 17/512 for delta >= 3 (boundary s = 3, a = 2 gives
A0 = 43/256 exactly), although they fail case (i).  Hence the
stage 62 wrapper extends to s = 4 (any a >= 1) and s = 3, a >= 2.
Still remaining: s = 2 (any a, A0 > 1/4) and s = 3, a = 1
(A0 = 27/128), which fail case (ii) too, plus the (3,1)/(2,1)
z-correlation cases, z/zstar relations and the c lower bound.
Extremality in part-goal parameters is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage63

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich
open CollatzConjecture.ThrDExtremalityCounts
open CollatzConjecture.ThrDExtremalityStage59
open CollatzConjecture.ThrDExtremalityStage60
open CollatzConjecture.ThrDExtremalityStage61
open CollatzConjecture.ThrDExtremalityStage62

theorem a0_eps_bounds_case_two (s a delta : ℕ)
    (hcase : (s = 3 ∧ (a = 2 ∨ a = 3)) ∨ (s = 4 ∧ a = 1))
    (hdelta : 3 ≤ delta) :
    0 ≤ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a)
      ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) ≤ 43 / 256
      ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s) / 2 ^ (s + a + 1 + delta)
          ≤ 17 / 512 := by
  have heps : ∀ (C : ℝ) (k : ℕ), 0 ≤ C →
      C / 2 ^ (k + 1 + delta) ≤ C / 2 ^ (k + 1 + 3) := by
    intro C k hC
    apply div_le_div_of_nonneg_left hC (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rcases hcase with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    calc ((2 : ℝ) ^ 2 + (3 / 2) ^ 3) / 2 ^ (3 + 2 + 1 + delta)
        ≤ ((2 : ℝ) ^ 2 + (3 / 2) ^ 3) / 2 ^ (3 + 2 + 1 + 3) :=
          heps _ _ (by norm_num)
      _ ≤ 17 / 512 := by norm_num
  · refine ⟨by norm_num, by norm_num, ?_⟩
    calc ((2 : ℝ) ^ 3 + (3 / 2) ^ 3) / 2 ^ (3 + 3 + 1 + delta)
        ≤ ((2 : ℝ) ^ 3 + (3 / 2) ^ 3) / 2 ^ (3 + 3 + 1 + 3) :=
          heps _ _ (by norm_num)
      _ ≤ 17 / 512 := by norm_num
  · refine ⟨by norm_num, by norm_num, ?_⟩
    calc ((2 : ℝ) ^ 1 + (3 / 2) ^ 4) / 2 ^ (4 + 1 + 1 + delta)
        ≤ ((2 : ℝ) ^ 1 + (3 / 2) ^ 4) / 2 ^ (4 + 1 + 1 + 3) :=
          heps _ _ (by norm_num)
      _ ≤ 17 / 512 := by norm_num

theorem cdea_le_max_sandwich_counts_stage63 (s delta d a : ℕ) (c : ℝ)
    {z z3 zstar W Wstar corr : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hs : 3 ≤ s)
    (hsmall : 6 ≤ s ∨ s = 5 ∨ s = 4 ∨ (s = 3 ∧ 2 ≤ a)) (hsd : 3 ≤ s + delta)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcase :
      (2 < z ∧ z ≤ 3)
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
  rcases hsmall with h6 | rfl | rfl | ⟨rfl, ha2⟩
  · exact cdea_le_max_sandwich_counts_stage62 _ _ _ _ _ had ha hs
      (Or.inl h6) hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc hcase
  · exact cdea_le_max_sandwich_counts_stage62 _ _ _ _ _ had ha hs
      (Or.inr (Or.inl rfl)) hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar
      hzle hc hcase
  · by_cases ha2 : 2 ≤ a
    · exact cdea_le_max_sandwich_counts_stage62 _ _ _ _ _ had ha hs
        (Or.inr (Or.inr (Or.inl ⟨rfl, ha2⟩))) hsd hd2 hD hdelta hzp hW hWs
        hz1 hz2 hzstar hzle hc hcase
    · have ha1 : a = 1 := by omega
      subst ha1
      have hb := a0_eps_bounds_case_two 4 1 delta
        (Or.inr ⟨rfl, rfl⟩) (by omega)
      apply cdea_le_max_sandwich_counts_stage60 _ _ _ _ _ had ha
        (by omega) hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc
      rcases hcase with h | h | h
      · exact Or.inr (Or.inl ⟨hb.1, hb.2.1, hb.2.2, h.1, h.2⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · by_cases ha4 : 4 ≤ a
    · exact cdea_le_max_sandwich_counts_stage62 _ _ _ _ _ had ha hs
        (Or.inr (Or.inr (Or.inr ⟨rfl, ha4⟩))) hsd hd2 hD hdelta hzp hW hWs
        hz1 hz2 hzstar hzle hc hcase
    · have ha23 : a = 2 ∨ a = 3 := by omega
      have hb := a0_eps_bounds_case_two 3 a delta
        (Or.inl ⟨rfl, ha23⟩) (by omega)
      apply cdea_le_max_sandwich_counts_stage60 _ _ _ _ _ had ha
        (by omega) hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc
      rcases hcase with h | h | h
      · exact Or.inr (Or.inl ⟨hb.1, hb.2.1, hb.2.2, h.1, h.2⟩)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

#print axioms a0_eps_bounds_case_two
#print axioms cdea_le_max_sandwich_counts_stage63
end CollatzConjecture.ThrDExtremalityStage63
