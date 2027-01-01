import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage80

/-! Stage 81 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): all-s assembly.  Stage 79 covers s >= 2 and
stage 80 covers s <= 1, both at delta >= D >= 3 under
hzp : 2^a < ((3/2)^s * (3/2)^d) * (1/2)^(s+delta), a <= d,
d >= 2, thr_D <= c, with zstar in lattice form
zstar = (3/2)^(3+t) / 2^(D+2) in (2,3].  This file combines
them into a single theorem for every s.  Remaining: full
part-goal assembly (r, k, counts a = r-s, d = k-s,
g = s+delta, e = s, beta orders), discharging hzp / d >= 2 /
a <= d in goal parameters, zstar existence/uniqueness in
goal form, c < 2; extremality is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage81

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage79
open CollatzConjecture.ThrDExtremalityStage80

theorem cdea_le_max_sandwich_counts_stage81 (s delta d a t : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : a ≤ d)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : D ≤ delta)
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
  by_cases hs : 2 ≤ s
  · exact cdea_le_max_sandwich_counts_stage79 s delta d a t c
      had hs hd2 hD hdelta hzp hWs hzstar hzstar3 hzdef hc
  · exact cdea_le_max_sandwich_counts_stage80 s delta d a c
      had (by omega) hd2 hD hdelta hzp hWs hzstar hzstar3 hc

#print axioms cdea_le_max_sandwich_counts_stage81
end CollatzConjecture.ThrDExtremalityStage81
