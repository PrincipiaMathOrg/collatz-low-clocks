import Mathlib
import Collatz.Community.Ledger.ThrDDispatch2

/-! [lean-c] Stage 50 draft for lean-18a4a177c455: max form of
stage 25 dispatch2.  Under exactly the dispatch2 hypotheses,
beta(C^g D^d E^e A^a) is at most the max of the ACDE, DEAC and
ACDE(m=r) partners.  Feeding hcase from the thr_D case analysis
and identifying z with z*(D) are later stages, NOT claimed;
extremality in the part-goal parameters NOT established. -/

namespace CollatzConjecture.ThrDExtremalityMax

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDDispatch2

theorem cdea_le_max_of_dispatch2 (g d e a : ℕ) (c thr : ℝ)
    (had : a ≤ d)
    (hX : (1 / 2 : ℝ) ^ a < 1) (hY : (1 / 2 : ℝ) ^ g < 1)
    (hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d)
      - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e)
    (hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
      - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))
    (hdenL : 0 < 2 * (3 / 2 : ℝ) ^ e * (1 / 2) ^ a * (3 / 2) ^ d
      - (3 / 2) ^ e * (1 / 2) ^ a - 1)
    (hthr : thr ≤ c)
    (hcase : min ((2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d * (1 / 2) ^ g)
          + 2 * (3 / 2) ^ e - 4)
        / (2 * ((3 / 2) ^ e * (3 / 2) ^ d)
          - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e))
        ((2 * (3 / 2 : ℝ) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
            - 4 * (1 - (1 / 2) ^ a))
          / (2 * ((3 / 2) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
            - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)))
        ≤ thr
      ∨ (2 - 4 * (1 / 2 : ℝ) ^ a + 2 * (3 / 2) ^ e * (1 / 2) ^ a)
          / (2 * (3 / 2) ^ e * (1 / 2) ^ a * (3 / 2) ^ d
            - (3 / 2) ^ e * (1 / 2) ^ a - 1)
        ≥ min ((2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d * (1 / 2) ^ g)
              + 2 * (3 / 2) ^ e - 4)
            / (2 * ((3 / 2) ^ e * (3 / 2) ^ d)
              - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e))
            ((2 * (3 / 2 : ℝ) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
                - 4 * (1 - (1 / 2) ^ a))
              / (2 * ((3 / 2) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
                - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)))) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
      ≤ max (betaE e (betaD d c (betaC g c (betaA a 0))))
          (max (betaC g c (betaA a (betaE e (betaD d c 0))))
            (betaE (e + a) (betaD (d - a) c
              (betaC (g + a) c (betaA 0 0))))) := by
  rcases dispatch2 g d e a c thr had hX hY hdenA hdenM hdenL
      hthr hcase with h | h | h
  · exact le_trans h (le_max_left _ _)
  · exact le_trans h (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans h (le_trans (le_max_right _ _) (le_max_right _ _))

end CollatzConjecture.ThrDExtremalityMax
