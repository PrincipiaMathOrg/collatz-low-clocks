import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage76

/-! Stage 77 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): assembly of all cases s >= 2, a >= 0 at
delta = D >= 3 in part-goal parameters
(zstar = (3/2)^(3+t)/2^(D+2) in (2,3]).  The case a = 0 is
trivial: betaA 0 is the identity, so the left side equals the
first term of the max.  For a >= 1 with s >= 3 or a = 1 this is
stage 75; for s = 2, a >= 2 this is stage 76 (L-branch).
Remaining: delta > D for s >= 3 (stage 76 already allows any
delta >= 1 at s = 2, a >= 2), s <= 1, and extremality, which
is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage77

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage65
open CollatzConjecture.ThrDExtremalityStage75
open CollatzConjecture.ThrDExtremalityStage76

theorem cdea_le_max_sandwich_counts_stage77 (s delta d a t : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : a ≤ d) (hs : 2 ≤ s)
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
  by_cases ha0 : a = 0
  · subst ha0
    have hthr := thr_bounds D zstar Wstar hD hWs hzstar hzstar3
    refine ⟨?_, hthr.1, hthr.2, hc⟩
    show betaE s (betaD d c (betaC (s + delta) c 0)) ≤ _
    exact le_max_left _ _
  · have ha : 1 ≤ a := by omega
    by_cases hcov : 3 ≤ s ∨ a = 1
    · exact cdea_le_max_sandwich_counts_stage75 s delta d a t c
        had ha hs hcov hd2 hD hdelta hzp hWs hzstar hzstar3 hzdef hc
    · have hs2 : s = 2 := by omega
      have ha2 : 2 ≤ a := by omega
      subst hs2
      have hzp2 : (2 : ℝ) ^ a
          < ((3 / 2) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta) := hzp
      exact cdea_le_max_sandwich_counts_stage76_s2 delta d a c
        had ha2 hd2 hD (by omega) hzp2 hWs hzstar hzstar3 hc

#print axioms cdea_le_max_sandwich_counts_stage77
end CollatzConjecture.ThrDExtremalityStage77
