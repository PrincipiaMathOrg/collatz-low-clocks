import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage73

/-! Stage 74 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): the (s,a) = (3,1) sandwich at thr <= c, weakening
the stage 71 s3 hypothesis (80/247)/2^D <= c.  Apply the stage 72
general wrapper at s = 3, a = 1, z = zstar, z3 = zp, corr = 1/144:
its hcase branches (iii)/(iv) are supplied by stage 71 z3_case
(from the lattice relation z3_lattice) together with the stage 66
an_s3_bound.  Together with stage 73 (plain branch s >= 3 except
(3,1)) and stage 71 s2, all s >= 3, a >= 1 and (2,1) are now at
thr <= c in part-goal parameters (delta = D).  Remaining: s = 2,
a >= 2, delta > D, a = 0, L >= c_M, and extremality, which is
NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage74

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage66
open CollatzConjecture.ThrDExtremalityStage71
open CollatzConjecture.ThrDExtremalityStage72

theorem cdea_le_max_sandwich_counts_stage74_s3 (delta d t : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : 1 ≤ d) (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ 1
      < ((3 / 2) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hzdef : zstar = (3 / 2 : ℝ) ^ (3 + t) / 2 ^ (D + 2))
    (hc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c) :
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
            - (3 / 2) ^ 3 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)))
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
  subst hdelta
  have hz3 : (2 : ℝ)
      < ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta) := by
    simpa using hzp
  have hbound := an_s3_bound delta d delta hD rfl hz3
  have hzcase := z3_case hzstar hzstar3 hz3 (z3_lattice delta d t hzdef)
  have hcase :
      (0 ≤ ((2 : ℝ) ^ 1 + (3 / 2) ^ 3 - 2) / 2 ^ (3 + 1) ∧ ((2 : ℝ) ^ 1 + (3 / 2) ^ 3 - 2) / 2 ^ (3 + 1) ≤ (1 / 2) * (9 / 32)
        ∧ ((2 : ℝ) ^ 1 + (3 / 2) ^ 3) / 2 ^ (3 + 1 + 1 + delta) ≤ 17 / 1024 ∧ 2 < zstar ∧ zstar ≤ 3)
      ∨ (0 ≤ ((2 : ℝ) ^ 1 + (3 / 2) ^ 3 - 2) / 2 ^ (3 + 1) ∧ ((2 : ℝ) ^ 1 + (3 / 2) ^ 3 - 2) / 2 ^ (3 + 1) ≤ 43 / 256
        ∧ ((2 : ℝ) ^ 1 + (3 / 2) ^ 3) / 2 ^ (3 + 1 + 1 + delta) ≤ 17 / 512 ∧ 2 < zstar ∧ zstar ≤ 3)
      ∨ (8 / 3 < zstar ∧ zstar ≤ 3 ∧ 3 * zstar / 4 ≤ ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta)
        ∧ (2 : ℝ) ^ delta * ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3)) ≤ 1 / 8 + 11 / (64 * (((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))) + 1 / 144 ∧ (1 / 144 : ℝ) ≤ 1 / 144)
      ∨ (2 < zstar ∧ zstar ≤ 8 / 3 ∧ 9 * zstar / 8 ≤ ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta)
        ∧ (2 : ℝ) ^ delta * ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3)) ≤ 1 / 8 + 11 / (64 * (((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))) + 1 / 144 ∧ (1 / 144 : ℝ) ≤ 5 / 96) := by
    rcases hzcase with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, hbound, le_refl _⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2, hbound, by norm_num⟩))
  exact cdea_le_max_sandwich_counts_stage72 3 delta d 1 c
    (z := zstar) (z3 := ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))
    (zstar := zstar) (W := Wstar) (Wstar := Wstar)
    (corr := 1 / 144) (D := delta)
    had (by norm_num) (by norm_num) (by omega) hd2 hD rfl hzp hWs hWs
    hzstar hzstar3 hzstar (le_refl _) hc hcase

#print axioms cdea_le_max_sandwich_counts_stage74_s3
end CollatzConjecture.ThrDExtremalityStage74
