import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityC80

/-! [lean-c] Stage 55 DRAFT do-not-submit seq-gated after stage
54 for lean-18a4a177c455: stage 54 with zstar = z, Wstar = W.
Explicit cA/cM identification hypotheses retained; proving them
from part-goal parameters NOT claimed; extremality NOT
established. -/

namespace CollatzConjecture.ThrDExtremalityC80Self

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityC80

theorem cdea_le_max_of_case_c80_self (g d e a : ℕ) (c : ℝ)
    {cA cM AN A0 eps corr z z3 W : ℝ} {D : ℕ}
    (had : a ≤ d)
    (hX : (1 / 2 : ℝ) ^ a < 1) (hY : (1 / 2 : ℝ) ^ g < 1)
    (hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d)
      - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e)
    (hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
      - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))
    (hdenL : 0 < 2 * (3 / 2 : ℝ) ^ e * (1 / 2) ^ a * (3 / 2) ^ d
      - (3 / 2) ^ e * (1 / 2) ^ a - 1)
    (hW : W = z * 2 ^ (D + 2)) (hWs : W = z * 2 ^ (D + 2))
    (hcA : cA = AN / 2 ^ D) (hD : 3 ≤ D)
    (hz1 : 2 < z) (hz2 : z ≤ 3)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcAid : cA = ((2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d * (1 / 2) ^ g)
          + 2 * (3 / 2) ^ e - 4)
        / (2 * ((3 / 2) ^ e * (3 / 2) ^ d)
          - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e)))
    (hcMid : cM = ((2 * (3 / 2 : ℝ) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
            - 4 * (1 - (1 / 2) ^ a))
          / (2 * ((3 / 2) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
            - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))))
    (hcase :
      (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < z ∧ z ≤ 3)
      ∨ (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < z ∧ z ≤ 3)
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
      ≤ max (betaE e (betaD d c (betaC g c (betaA a 0))))
          (max (betaC g c (betaA a (betaE e (betaD d c 0))))
            (betaE (e + a) (betaD (d - a) c
              (betaC (g + a) c (betaA 0 0)))))
      ∧ min cA cM < c ∧ cA < c := by
  exact cdea_le_max_of_case_c80 g d e a c had hX hY hdenA hdenM
    hdenL hW hW hcA hD hz1 hz2 hz1 (le_refl z) hc hcAid hcMid
    hcase
end CollatzConjecture.ThrDExtremalityC80Self
