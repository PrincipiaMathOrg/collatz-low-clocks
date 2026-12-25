import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityCounts

/-! [lean-c] Stage 58 DRAFT do-not-submit seq-gated after stage
57 for lean-18a4a177c455: z set to the counts value
(3/2)^(s+d)/2^(s+delta) (= paper W*Y, W=(3/2)^(s+d),
Y=2^-(s+delta)), W set to z*2^(D+2) discharging hW by rfl, and
AN set to 2^D * c_A discharging hcA.  Remaining hypotheses:
had, hX, hY, denominators, 2 < z_counts <= 3, zstar relations,
hc, and hcase normalized bounds on 2^D*c_A.  Extremality in
part-goal parameters NOT established. -/

namespace CollatzConjecture.ThrDExtremalityCountsZ

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityCounts

theorem cdea_le_max_sandwich_counts_z (s delta d a : ℕ) (c : ℝ)
    {A0 eps corr z3 zstar Wstar : ℝ} {D : ℕ}
    (had : a ≤ d)
    (hX : (1 / 2 : ℝ) ^ a < 1) (hY : (1 / 2 : ℝ) ^ (s + delta) < 1)
    (hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d)
      - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)
    (hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
      - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))
    (hdenL : 0 < 2 * (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
      - (3 / 2) ^ s * (1 / 2) ^ a - 1)
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hD : 3 ≤ D)
    (hz1 : 2 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta))) (hz2 : ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)))
    (hc : (80 / 247) / 2 ^ D ≤ c)
    (hcase :
      ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 3)
      ∨ ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 3)
      ∨ (8 / 3 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 3 ∧ 3 * ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) / 4 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) ≤ 8 / 3 ∧ 9 * ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) / 8 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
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
  have hcA : ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) = (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) / 2 ^ D := by
    rw [mul_div_cancel_left₀ _ (pow_ne_zero D (by norm_num : (2 : ℝ) ≠ 0))]
  exact cdea_le_max_sandwich_counts (z := ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta))) (W := ((3 / 2 : ℝ) ^ (s + d) / 2 ^ (s + delta)) * 2 ^ (D + 2)) (AN := 2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
          - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) s delta d a c had hX hY
    hdenA hdenM hdenL rfl hWs hcA hD hz1 hz2 hzstar hzle hc hcase
end CollatzConjecture.ThrDExtremalityCountsZ
