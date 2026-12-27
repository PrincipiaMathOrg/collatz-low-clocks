import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage68

/-! Stage 69 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): discharge the stage 68 hypothesis zstar <= zp from
the lattice relation zp = (3/2)^k * zstar with k an integer
(zp = (3/2)^(d+2) / 2^(D+2) and zstar = (3/2)^(3+t) / 2^(D+2)
give k = d - 1 - t), and weaken the c hypothesis for the (2,1)
sandwich conclusion from (80/247)/2^D <= c to thr <= c.  The
lattice step: zp > 2 and zstar <= 3 give zp/zstar > 2/3, so
k <= -1 (ratio <= 2/3) is excluded and k >= 0 gives zp >= zstar.
The strict c_A < c conclusion of stage 68 is dropped, since it
used the stronger c bound.  Remaining: instantiating the lattice
relation and thr <= c in part-goal parameters, the other (s,a)
cases at thr <= c, and extremality, which is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage69

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityMax
open CollatzConjecture.ThrDExtremalityStage65
open CollatzConjecture.ThrDExtremalityStage68

theorem lattice_zstar_le {zp zstar : ℝ} (hzp : 2 < zp)
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (h : ∃ k : ℤ, zp = (3 / 2 : ℝ) ^ k * zstar) :
    zstar ≤ zp := by
  rcases h with ⟨k, hk⟩
  have hzpos : (0 : ℝ) < zstar := by linarith
  have hratio : (2 / 3 : ℝ) < (3 / 2) ^ k := by
    have h1 : (2 / 3 : ℝ) * zstar < zp := by linarith
    rw [hk] at h1
    exact lt_of_mul_lt_mul_right h1 hzpos.le
  by_cases hk0 : 0 ≤ k
  · have hge : (1 : ℝ) ≤ (3 / 2) ^ k :=
      one_le_zpow₀ (by norm_num) hk0
    rw [hk]
    calc zstar = 1 * zstar := by ring
      _ ≤ (3 / 2 : ℝ) ^ k * zstar :=
        mul_le_mul_of_nonneg_right hge hzpos.le
  · have hle : (3 / 2 : ℝ) ^ k ≤ 2 / 3 := by
      calc (3 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 2 / 3 := by norm_num
    linarith

theorem cdea_le_max_sandwich_counts_stage69_s2 (delta d : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : 1 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) < ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hlat : ∃ k : ℤ,
      ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)
        = (3 / 2) ^ k * zstar)
    (hc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c) :
    betaA 1 (betaE 2 (betaD d c (betaC (2 + delta) c 0)))
      ≤ max (betaE 2 (betaD d c (betaC (2 + delta) c (betaA 1 0))))
          (max (betaC (2 + delta) c (betaA 1 (betaE 2 (betaD d c 0))))
            (betaE (2 + 1) (betaD (d - 1) c
              (betaC (2 + delta + 1) c (betaA 0 0)))))
      ∧ zstar ≤ ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)
      ∧ min ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
          + 2 * (3 / 2) ^ 2 - 4)
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
          - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta) - (3 / 2) ^ 2))
          ((2 * (3 / 2 : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
            - 4 * (1 - (1 / 2) ^ 1))
          / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d) * (1 - (1 / 2) ^ 1)
            - (3 / 2) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1))) ≤ c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D := by
  set W : ℝ := (3 / 2) ^ 2 * (3 / 2) ^ d with hWdef
  set zp : ℝ := W * (1 / 2) ^ (2 + delta) with hzpdef
  have hdpow : (3 / 2 : ℝ) ≤ (3 / 2) ^ d := by
    calc (3 / 2 : ℝ) = (3 / 2) ^ 1 := by norm_num
      _ ≤ (3 / 2) ^ d := pow_le_pow_right₀ (by norm_num) had
  have hWge : (27 / 8 : ℝ) ≤ W := by
    rw [hWdef]
    nlinarith [hdpow]
  have hzple : zp ≤ W / 32 := by
    have hhalf : (1 / 2 : ℝ) ^ (2 + delta) ≤ 1 / 32 := by
      calc (1 / 2 : ℝ) ^ (2 + delta) ≤ (1 / 2) ^ 5 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (by omega)
        _ = 1 / 32 := by norm_num
    have hWpos : (0 : ℝ) ≤ W := by rw [hWdef]; positivity
    rw [hzpdef]
    have h := mul_le_mul_of_nonneg_left hhalf hWpos
    linarith
  have hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d)
      - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta)
      - (3 / 2) ^ 2 := by
    have h1 : (3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta) = zp := rfl
    rw [h1]
    nlinarith [hWge, hzple]
  have hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 - (1 / 2) ^ 1)
      - (3 / 2) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1) := by
    have h1 : 2 * W * (1 - (1 / 2 : ℝ) ^ 1)
        - (3 / 2) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
        = W - 9 / 4 := by ring
    rw [show ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) = W from rfl, h1]
    linarith
  have hdenL : 0 < 2 * (3 / 2 : ℝ) ^ 2 * (1 / 2) ^ 1 * (3 / 2) ^ d
      - (3 / 2) ^ 2 * (1 / 2) ^ 1 - 1 := by
    have h1 : 2 * (3 / 2 : ℝ) ^ 2 * (1 / 2) ^ 1 * (3 / 2) ^ d
        - (3 / 2) ^ 2 * (1 / 2) ^ 1 - 1
        = (9 / 4) * (3 / 2) ^ d - 17 / 8 := by ring
    rw [h1]
    nlinarith [hdpow]
  have hzle : zstar
      ≤ ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta) :=
    lattice_zstar_le hzp hzstar hzstar3 hlat
  have hthr := thr_bounds D zstar Wstar hD hWs hzstar hzstar3
  have hmin := min_s2_le_thr delta d D zstar Wstar hD hdelta hzp hWs
    hzstar hzle
  have hbeta := cdea_le_max_of_dispatch2 (2 + delta) d 2 1 c
    (min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
      ((5 / 2) / (Wstar - 9 / 4)))
    had (by norm_num)
    (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    hdenA hdenM hdenL hc
    (Or.inl hmin)
  exact ⟨hbeta, hzle, le_trans hmin hc, hthr.1, hthr.2⟩

#print axioms lattice_zstar_le
#print axioms cdea_le_max_sandwich_counts_stage69_s2
end CollatzConjecture.ThrDExtremalityStage69
