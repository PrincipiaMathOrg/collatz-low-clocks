import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage83

/-! Stage 84 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): discharge the `hzp` hypothesis `z > 2^a`.
When `z <= 2^a` (i.e. `X * z <= 1` for `X = (1/2)^a`), the
weighted identity of n-e59015c04f,
`X/(1-X) * (ACDE - CDEA) + 1/(1-Y) * (DEAC - CDEA)
  = (c + 2) * (1 - X * z)`,
with `Y = (1/2)^g`, `z = (3/2)^s * (3/2)^d * Y`, forces one of
the ACDE / DEAC partners to dominate CDEA for `c >= -2`
(the case `a = 0` is equality with ACDE).  Combined with
stage 83 this gives the sandwich with no `hzp` hypothesis.
Remaining: full beta-order assembly in the part goal;
extremality is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage84

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage83

theorem weighted_identity {g d s a : ℕ} (ha : 1 ≤ a) (hg : 1 ≤ g)
    (c : ℝ) :
    (1 / 2 : ℝ) ^ a / (1 - (1 / 2) ^ a)
        * (betaE s (betaD d c (betaC g c (betaA a 0)))
          - betaA a (betaE s (betaD d c (betaC g c 0))))
      + 1 / (1 - (1 / 2) ^ g)
        * (betaC g c (betaA a (betaE s (betaD d c 0)))
          - betaA a (betaE s (betaD d c (betaC g c 0))))
      = (c + 2) * (1 - (1 / 2) ^ a
          * (((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ g)) := by
  have hX : (1 / 2 : ℝ) ^ a < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hY : (1 / 2 : ℝ) ^ g < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  simp only [betaA_closed, betaE_closed, betaD_closed, betaC_closed]
  field_simp
  ring

theorem sandwich_of_z_le {g d s a : ℕ} (hg : 1 ≤ g) (c : ℝ)
    (hc : -2 ≤ c)
    (hz : ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ g ≤ (2 : ℝ) ^ a) :
    betaA a (betaE s (betaD d c (betaC g c 0)))
      ≤ max (betaE s (betaD d c (betaC g c (betaA a 0))))
          (betaC g c (betaA a (betaE s (betaD d c 0)))) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact le_max_left _ _
  · have hXpos : (0 : ℝ) < (1 / 2) ^ a := by positivity
    have hX : (1 / 2 : ℝ) ^ a < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hY : (1 / 2 : ℝ) ^ g < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hXz : (1 / 2 : ℝ) ^ a
        * (((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ g) ≤ 1 := by
      have h1 : (1 / 2 : ℝ) ^ a
          * (((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ g)
          ≤ (1 / 2) ^ a * (2 : ℝ) ^ a :=
        mul_le_mul_of_nonneg_left hz hXpos.le
      have h2 : (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ a = 1 := by
        rw [← mul_pow]
        norm_num
      linarith
    have hid := weighted_identity (g := g) (d := d) (s := s) (a := a) ha hg c
    have hrhs : (0 : ℝ) ≤ (c + 2) * (1 - (1 / 2) ^ a
        * (((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ g)) :=
      mul_nonneg (by linarith) (by linarith)
    by_contra hcon
    push_neg at hcon
    have hcon1 := lt_of_le_of_lt (le_max_left _ _) hcon
    have hcon2 := lt_of_le_of_lt (le_max_right _ _) hcon
    have hcoef1 : (0 : ℝ) < (1 / 2) ^ a / (1 - (1 / 2) ^ a) :=
      div_pos hXpos (by linarith)
    have hcoef2 : (0 : ℝ) < 1 / (1 - (1 / 2) ^ g) :=
      div_pos one_pos (by linarith)
    have hneg1 := mul_neg_of_pos_of_neg hcoef1
      (sub_neg.mpr hcon1)
    have hneg2 := mul_neg_of_pos_of_neg hcoef2
      (sub_neg.mpr hcon2)
    linarith

theorem cdea_le_max_sandwich_counts_stage84 (r k s delta t : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (hsr : s ≤ r) (hsk : s ≤ k)
    (hD : 3 ≤ D) (hdelta : D ≤ delta)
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
  by_cases hzp : (2 : ℝ) ^ (r - s)
      < ((3 / 2) ^ s * (3 / 2) ^ (k - s)) * (1 / 2) ^ (s + delta)
  · exact cdea_le_max_sandwich_counts_stage83 r k s delta t c hsr hsk
      hD hdelta hzp hWs hzstar hzstar3 hzdef hc hc2
  · push_neg at hzp
    have hthr := CollatzConjecture.ThrDExtremalityStage65.thr_bounds
      D zstar Wstar hD hWs hzstar hzstar3
    have hcpos : (0 : ℝ) < (5 / 24) / 2 ^ D := by positivity
    have hbeta := sandwich_of_z_le (g := s + delta) (d := k - s)
      (s := s) (a := r - s) (by omega) c (by linarith) hzp
    exact ⟨le_trans hbeta (by
      apply max_le_max le_rfl
      exact le_max_left _ _), hthr.1, hthr.2, hc⟩

#print axioms weighted_identity
#print axioms sandwich_of_z_le
#print axioms cdea_le_max_sandwich_counts_stage84
end CollatzConjecture.ThrDExtremalityStage84
