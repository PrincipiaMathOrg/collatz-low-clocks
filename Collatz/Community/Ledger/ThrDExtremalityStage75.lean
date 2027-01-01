import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage74

/-! Stage 75 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): assembly of all covered cases at thr <= c in
part-goal parameters (delta = D >= 3, zstar = (3/2)^(3+t)/2^(D+2)
in (2,3]).  For s >= 2, a >= 1 with s >= 3 or a = 1, the sandwich
conclusion holds: plain branch s >= 3 except (3,1) by stage 73,
(3,1) by stage 74, (2,1) by stage 71.  The remaining case
s = 2, a >= 2 is NOT covered here: min(c_A,c_M) <= thr is false
in general there (exact witness a = 2, D = 3, zp = 41/10,
zstar = 3: normalized min = 0.2496... > 5/24), so it needs the
L-branch.  Also remaining: delta > D, a = 0, L >= c_M, and
extremality, which is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage75

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage71
open CollatzConjecture.ThrDExtremalityStage73
open CollatzConjecture.ThrDExtremalityStage74

theorem cdea_le_max_sandwich_counts_stage75 (s delta d a t : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : a ≤ d) (ha : 1 ≤ a) (hs : 2 ≤ s)
    (hcov : 3 ≤ s ∨ a = 1)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hzdef : zstar = (3 / 2 : ℝ) ^ (3 + t) / 2 ^ (D + 2))
    (hc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c) :
    betaA a (betaE s (betaD d c (betaC (s + delta) c 0)))
      ≤ max (betaE s (betaD d c (betaC (s + delta) c (betaA a 0))))
          (max (betaC (s + delta) c (betaA a (betaE s (betaD d c 0))))
            (betaE (s + a) (betaD (d - a) c
              (betaC (s + delta + a) c (betaA 0 0)))))
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c := by
  by_cases hs3 : 3 ≤ s
  · by_cases h31 : s = 3 ∧ a = 1
    · obtain ⟨rfl, rfl⟩ := h31
      have h := cdea_le_max_sandwich_counts_stage74_s3 delta d t c
        (by omega) hd2 hD hdelta hzp hWs hzstar hzstar3 hzdef hc
      exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · have hplain : 6 ≤ s ∨ s = 5 ∨ s = 4 ∨ (s = 3 ∧ 2 ≤ a) := by
        by_cases h3 : s = 3
        · exact Or.inr (Or.inr (Or.inr ⟨h3, by omega⟩))
        · by_cases h4 : s = 4
          · exact Or.inr (Or.inr (Or.inl h4))
          · by_cases h5 : s = 5
            · exact Or.inr (Or.inl h5)
            · exact Or.inl (by omega)
      have h := cdea_le_max_sandwich_counts_stage73 s delta d a c
        (z := zstar) (zstar := zstar) (W := Wstar) (Wstar := Wstar)
        (D := D)
        had ha hs3 hplain (by omega) hd2 hD hdelta hzp hWs hWs
        hzstar hzstar3 hzstar (le_refl _) hc
      exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · have hs2 : s = 2 := by omega
    have ha1 : a = 1 := by
      rcases hcov with h | h
      · omega
      · exact h
    subst hs2
    subst ha1
    have hzp2 : (2 : ℝ)
        < ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta) := by
      simpa using hzp
    have h := cdea_le_max_sandwich_counts_stage71_s2 delta d t c
      (by omega) hD hdelta hzp2 hWs hzstar hzstar3 hzdef hc
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2, hc⟩

#print axioms cdea_le_max_sandwich_counts_stage75
end CollatzConjecture.ThrDExtremalityStage75
