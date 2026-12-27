import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage82

/-! Stage 83 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): discharge `r <= k` and `s + 2 <= k` from `hzp`.
Indeed the right side of `hzp` equals
`(3/4)^s * (3/2)^(k-s) * (1/2)^delta <= (3/2)^(k-s) / 8`
for `delta >= 3`, while the left side is `2^(r-s) >= 1`; this
forces `k - s >= 2` and `r - s <= k - s`.  Stage 82 is then
restated without the `hrk` / `hk2` hypotheses.  Remaining:
discharging `hzp` itself in goal parameters and full beta-order
assembly; extremality is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage83

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage82

theorem hzp_rhs_le {s k delta : ℕ} (hdelta : 3 ≤ delta) :
    ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s)) * (1 / 2) ^ (s + delta)
      ≤ (3 / 2) ^ (k - s) / 8 := by
  have heq : ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s)) * (1 / 2) ^ (s + delta)
      = (3 / 4) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ delta := by
    have h34eq : (3 / 4 : ℝ) ^ s = (3 / 2) ^ s * (1 / 2) ^ s := by
      rw [← mul_pow]
      norm_num
    rw [pow_add, h34eq]
    ring
  have h34 : (3 / 4 : ℝ) ^ s ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hhalf : (1 / 2 : ℝ) ^ delta ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ delta ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hdelta
      _ = 1 / 8 := by norm_num
  have hpos : (0 : ℝ) ≤ (3 / 2) ^ (k - s) := by positivity
  rw [heq]
  have hA : (3 / 4 : ℝ) ^ s * (3 / 2) ^ (k - s) ≤ (3 / 2) ^ (k - s) :=
    mul_le_of_le_one_left hpos h34
  have hmul := mul_le_mul hA hhalf (by positivity : (0 : ℝ) ≤ (1 / 2) ^ delta)
    hpos
  calc (3 / 4 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ delta
      ≤ (3 / 2) ^ (k - s) * (1 / 8) := hmul
    _ = (3 / 2) ^ (k - s) / 8 := by ring

theorem r_le_k_of_hzp {r k s delta : ℕ} (hsk : s ≤ k)
    (hdelta : 3 ≤ delta)
    (hzp : (2 : ℝ) ^ (r - s)
      < ((3 / 2) ^ s * (3 / 2) ^ (k - s)) * (1 / 2) ^ (s + delta)) :
    r ≤ k := by
  by_contra hrk
  push_neg at hrk
  have h1 : (2 : ℝ) ^ (r - s) < (3 / 2) ^ (k - s) / 8 :=
    lt_of_lt_of_le hzp (hzp_rhs_le hdelta)
  have hpos : (0 : ℝ) < (3 / 2) ^ (k - s) := by positivity
  have h2 : (3 / 2 : ℝ) ^ (k - s) ≤ (2 : ℝ) ^ (k - s) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h3 : (2 : ℝ) ^ (k - s) < (2 : ℝ) ^ (r - s) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

theorem s_add_two_le_k_of_hzp {r k s delta : ℕ} (hsk : s ≤ k)
    (hdelta : 3 ≤ delta)
    (hzp : (2 : ℝ) ^ (r - s)
      < ((3 / 2) ^ s * (3 / 2) ^ (k - s)) * (1 / 2) ^ (s + delta)) :
    s + 2 ≤ k := by
  by_contra hk2
  push_neg at hk2
  have h1 : (2 : ℝ) ^ (r - s) < (3 / 2) ^ (k - s) / 8 :=
    lt_of_lt_of_le hzp (hzp_rhs_le hdelta)
  have h2 : (3 / 2 : ℝ) ^ (k - s) ≤ 3 / 2 := by
    calc (3 / 2 : ℝ) ^ (k - s) ≤ (3 / 2) ^ 1 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 3 / 2 := by norm_num
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - s) := one_le_pow₀ (by norm_num)
  linarith

theorem cdea_le_max_sandwich_counts_stage83 (r k s delta t : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (hsr : s ≤ r) (hsk : s ≤ k)
    (hD : 3 ≤ D) (hdelta : D ≤ delta)
    (hzp : (2 : ℝ) ^ (r - s)
      < ((3 / 2) ^ s * (3 / 2) ^ (k - s)) * (1 / 2) ^ (s + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hzdef : zstar = (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
    (hc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c) (hc2 : c < 2) :
    betaA (r - s) (betaE s (betaD (k - s) c (betaC (s + delta) c 0)))
      ≤ max (betaE s (betaD (k - s) c (betaC (s + delta) c (betaA (r - s) 0))))
          (max (betaC (s + delta) c (betaA (r - s) (betaE s (betaD (k - s) c 0))))
            (betaE (s + (r - s)) (betaD ((k - s) - (r - s)) c
              (betaC (s + delta + (r - s)) c (betaA 0 0)))))
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c := by
  have hdelta3 : 3 ≤ delta := le_trans hD hdelta
  exact cdea_le_max_sandwich_counts_stage82 r k s delta t c hsr hsk
    (r_le_k_of_hzp hsk hdelta3 hzp)
    (s_add_two_le_k_of_hzp hsk hdelta3 hzp)
    hD hdelta hzp hWs hzstar hzstar3 hzdef hc hc2

#print axioms hzp_rhs_le
#print axioms r_le_k_of_hzp
#print axioms s_add_two_le_k_of_hzp
#print axioms cdea_le_max_sandwich_counts_stage83
end CollatzConjecture.ThrDExtremalityStage83
