import Mathlib
import Collatz.Community.Ledger.ThrDExtremalitySandwich

/-! [lean-c] Stage 57 DRAFT do-not-submit seq-gated after stage
56 for lean-18a4a177c455: part-goal counts g = s + delta, e = s
substituted, cA/cM set to the paper roots of n-e59015c04f
(c_A = (2z+2V-4)/(2W-z-V), c_M = (2V(P-X)-4(1-X))/(2W(1-X)-V(P-X))
with V=(3/2)^s, W=V(3/2)^d, z=W/2^(s+delta), P=(3/2)^a, X=(1/2)^a;
identification verified exact, audit/verify_lean_c_18a4_identification_0307.py),
discharging hcAid/hcMid by rfl.  Remaining hypotheses (hcase
normalized bounds, hcA : c_A = AN/2^D, denominators, z/zstar
relations) NOT discharged; extremality in part-goal parameters
NOT established.  Note a = 0 makes the c_M denominator 0, so
hdenM excludes it (paper treats a=0 separately, D_A = 0). -/

namespace CollatzConjecture.ThrDExtremalityCounts

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalitySandwich

theorem cdea_le_max_sandwich_counts (s delta d a : ℕ) (c : ℝ)
    {AN A0 eps corr z z3 zstar W Wstar : ℝ} {D : ℕ}
    (had : a ≤ d)
    (hX : (1 / 2 : ℝ) ^ a < 1) (hY : (1 / 2 : ℝ) ^ (s + delta) < 1)
    (hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d)
      - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)
    (hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
      - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))
    (hdenL : 0 < 2 * (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
      - (3 / 2) ^ s * (1 / 2) ^ a - 1)
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hcA : ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) = AN / 2 ^ D) (hD : 3 ≤ D)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcase :
      (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < z ∧ z ≤ 3)
      ∨ (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < z ∧ z ≤ 3)
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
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
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c := by
  exact cdea_le_max_sandwich_of_case_c80 (s + delta) d s a c had hX hY
    hdenA hdenM hdenL hW hWs hcA hD hz1 hz2 hzstar hzle hc rfl rfl
    hcase
end CollatzConjecture.ThrDExtremalityCounts
