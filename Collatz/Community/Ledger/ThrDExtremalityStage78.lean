import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage77

/-! Stage 78 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): delta >= D assembly.  Stage 77 covers delta = D
for all s >= 2, a >= 0.  For delta > D, apply stage 77 at level
delta (with explicit delta-level zstar' lattice data as
hypotheses): thr_delta <= (16/55)/2^delta <= (8/55)/2^D
< (5/24)/2^D < thr_D <= c by thr_bounds, so the stage-77
hypothesis thr_delta <= c is discharged.  Existence of the
delta-level zstar' in (2,3] is NOT proved here; it is an
explicit hypothesis.  Remaining: that existence, s <= 1, and
extremality, which is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage78

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage65
open CollatzConjecture.ThrDExtremalityStage77

theorem cdea_le_max_sandwich_counts_stage78 (s delta d a t t' : ℕ) (c : ℝ)
    {zstar Wstar zstar' Wstar' : ℝ} {D : ℕ}
    (had : a ≤ d) (hs : 2 ≤ s)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : D ≤ delta)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hzdef : zstar = (3 / 2 : ℝ) ^ (3 + t) / 2 ^ (D + 2))
    (hWs' : Wstar' = zstar' * 2 ^ (delta + 2))
    (hzstar' : 2 < zstar') (hzstar3' : zstar' ≤ 3)
    (hzdef' : zstar' = (3 / 2 : ℝ) ^ (3 + t') / 2 ^ (delta + 2))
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
  have hthr := thr_bounds D zstar Wstar hD hWs hzstar hzstar3
  by_cases hEq : delta = D
  · have h := cdea_le_max_sandwich_counts_stage77 s delta d a t c
      had hs hd2 hD hEq hzp hWs hzstar hzstar3 hzdef hc
    exact ⟨h.1, hthr.1, hthr.2, hc⟩
  · have hgt : D + 1 ≤ delta := by omega
    have hdelta3 : 3 ≤ delta := by omega
    have hthr' := thr_bounds delta zstar' Wstar' hdelta3 hWs'
      hzstar' hzstar3'
    have hq : (0 : ℝ) < 2 ^ D := by positivity
    have hr : (0 : ℝ) < 2 ^ delta := by positivity
    have hpow : (2 : ℝ) ^ (D + 1) ≤ 2 ^ delta :=
      pow_le_pow_right₀ (by norm_num) hgt
    have hstep1 : (16 / 55 : ℝ) / 2 ^ delta ≤ (8 / 55) / 2 ^ D := by
      rw [div_le_iff₀ hr, div_mul_eq_mul_div, le_div_iff₀ hq]
      have h2 : (2 : ℝ) ^ (D + 1) = 2 * 2 ^ D := by
        rw [pow_succ]; ring
      nlinarith [hpow, hq]
    have hstep2 : (8 / 55 : ℝ) / 2 ^ D < (5 / 24) / 2 ^ D := by
      apply div_lt_div_of_pos_right _ hq
      norm_num
    have hc' : min ((2 * zstar' + 1 / 2) / (2 * Wstar' - zstar' - 9 / 4))
        ((5 / 2) / (Wstar' - 9 / 4)) ≤ c :=
      le_trans (le_trans hthr'.2 hstep1)
        (le_trans (le_of_lt hstep2) (le_trans (le_of_lt hthr.1) hc))
    have h := cdea_le_max_sandwich_counts_stage77 s delta d a t' c
      (D := delta) (zstar := zstar') (Wstar := Wstar')
      had hs hd2 hdelta3 rfl hzp hWs' hzstar' hzstar3' hzdef' hc'
    exact ⟨h.1, hthr.1, hthr.2, hc⟩

#print axioms cdea_le_max_sandwich_counts_stage78
end CollatzConjecture.ThrDExtremalityStage78
