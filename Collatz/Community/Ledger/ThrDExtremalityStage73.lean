import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage72

/-! Stage 73 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): plain-branch wrapper at thr <= c.  For s >= 3
except (s,a) = (3,1), the stage 72 hcase is discharged
unconditionally (delta = D >= 3) by the A0/eps bounds of
stages 61-63: case (i) for s >= 6, s = 5, (s = 4, a >= 2),
(s = 3, a >= 4); case (ii) for (s = 3, a = 2 or 3) and
(s = 4, a = 1).  Hence the stage 72 sandwich conclusion holds
at any c >= thr with only the z/zstar range hypotheses.
Remaining: (3,1) and s = 2 assembly in part-goal parameters
(stage 71), delta > D, a = 0 and L >= c_M cases, and
extremality, which is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage73

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage61
open CollatzConjecture.ThrDExtremalityStage62
open CollatzConjecture.ThrDExtremalityStage63
open CollatzConjecture.ThrDExtremalityStage72

theorem cdea_le_max_sandwich_counts_stage73 (s delta d a : ℕ) (c : ℝ)
    {z zstar W Wstar : ℝ} {D : ℕ}
    (had : a ≤ d)
    (ha : 1 ≤ a) (hs : 3 ≤ s)
    (hplain : 6 ≤ s ∨ s = 5 ∨ s = 4 ∨ (s = 3 ∧ 2 ≤ a))
    (hsd : 3 ≤ s + delta)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c) :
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
            - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)))
        ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c
:= by
  have hdelta3 : 3 ≤ delta := by omega
  have hcase :
      (0 ≤ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) ≤ (1 / 2) * (9 / 32)
        ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s) / 2 ^ (s + a + 1 + delta) ≤ 17 / 1024 ∧ 2 < z ∧ z ≤ 3)
      ∨ (0 ≤ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s - 2) / 2 ^ (s + a) ≤ 43 / 256
        ∧ ((2 : ℝ) ^ a + (3 / 2) ^ s) / 2 ^ (s + a + 1 + delta) ≤ 17 / 512 ∧ 2 < z ∧ z ≤ 3)
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ (0 : ℝ)
        ∧ (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ≤ 1 / 8 + 11 / (64 * (0 : ℝ)) + 0 ∧ (0 : ℝ) ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ (0 : ℝ)
        ∧ (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ≤ 1 / 8 + 11 / (64 * (0 : ℝ)) + 0 ∧ (0 : ℝ) ≤ 5 / 96) := by
    rcases hplain with hs6 | rfl | rfl | ⟨rfl, ha2⟩
    · exact Or.inl ⟨(a0_eps_bounds_s_ge_six s a delta hs6 ha hdelta3).1,
        (a0_eps_bounds_s_ge_six s a delta hs6 ha hdelta3).2.1,
        (a0_eps_bounds_s_ge_six s a delta hs6 ha hdelta3).2.2, hz1, hz2⟩
    · exact Or.inl ⟨(a0_eps_bounds_small_s 5 a delta (Or.inl ⟨rfl, ha⟩) hdelta3).1,
        (a0_eps_bounds_small_s 5 a delta (Or.inl ⟨rfl, ha⟩) hdelta3).2.1,
        (a0_eps_bounds_small_s 5 a delta (Or.inl ⟨rfl, ha⟩) hdelta3).2.2, hz1, hz2⟩
    · by_cases ha1 : a = 1
      · subst ha1
        exact Or.inr (Or.inl
          ⟨(a0_eps_bounds_case_two 4 1 delta (Or.inr ⟨rfl, rfl⟩) hdelta3).1,
          (a0_eps_bounds_case_two 4 1 delta (Or.inr ⟨rfl, rfl⟩) hdelta3).2.1,
          (a0_eps_bounds_case_two 4 1 delta (Or.inr ⟨rfl, rfl⟩) hdelta3).2.2, hz1, hz2⟩)
      · have ha2 : 2 ≤ a := by omega
        exact Or.inl ⟨(a0_eps_bounds_small_s 4 a delta (Or.inr (Or.inl ⟨rfl, ha2⟩)) hdelta3).1,
          (a0_eps_bounds_small_s 4 a delta (Or.inr (Or.inl ⟨rfl, ha2⟩)) hdelta3).2.1,
          (a0_eps_bounds_small_s 4 a delta (Or.inr (Or.inl ⟨rfl, ha2⟩)) hdelta3).2.2, hz1, hz2⟩
    · by_cases ha4 : 4 ≤ a
      · exact Or.inl ⟨(a0_eps_bounds_small_s 3 a delta (Or.inr (Or.inr ⟨rfl, ha4⟩)) hdelta3).1,
          (a0_eps_bounds_small_s 3 a delta (Or.inr (Or.inr ⟨rfl, ha4⟩)) hdelta3).2.1,
          (a0_eps_bounds_small_s 3 a delta (Or.inr (Or.inr ⟨rfl, ha4⟩)) hdelta3).2.2, hz1, hz2⟩
      · have ha23 : a = 2 ∨ a = 3 := by omega
        exact Or.inr (Or.inl
          ⟨(a0_eps_bounds_case_two 3 a delta (Or.inl ⟨rfl, ha23⟩) hdelta3).1,
          (a0_eps_bounds_case_two 3 a delta (Or.inl ⟨rfl, ha23⟩) hdelta3).2.1,
          (a0_eps_bounds_case_two 3 a delta (Or.inl ⟨rfl, ha23⟩) hdelta3).2.2, hz1, hz2⟩)
  exact cdea_le_max_sandwich_counts_stage72 s delta d a c
    (z := z) (z3 := 0) (zstar := zstar) (W := W) (Wstar := Wstar)
    (corr := 0) (D := D)
    had ha (by omega) hsd hd2 hD hdelta hzp hW hWs hz1 hz2 hzstar hzle hc hcase

#print axioms cdea_le_max_sandwich_counts_stage73
end CollatzConjecture.ThrDExtremalityStage73
