import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage75

/-! Stage 76 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): the exceptional case s = 2, a >= 2, via the
L-branch of dispatch2.  With V = (3/2)^2, U = (3/2)^d,
P = (3/2)^a, X = (1/2)^a, the L-root and the M-root satisfy the
exact identity
  Ln * Md - Mn * Ld = -(9U - 4) * (9PX - 5X - 4) / 4,
where Ln/Ld is L and Mn/Md is c_M.  For a >= 2,
9PX - 5X - 4 = 9(3/4)^a - 5(1/2)^a - 4 < 0 (a = 2 gives -3/4;
a >= 3 gives 9(3/4)^a <= 243/64 < 4), and U >= 9/4, so
L >= c_M >= min(c_A, c_M): dispatch2's right branch applies at
any c >= thr, with no lattice hypothesis.  Together with stage
75 this covers all s >= 2, a >= 1 at delta = D.  Remaining:
delta > D for s >= 3, a = 0, and extremality, which is NOT
established. -/

namespace CollatzConjecture.ThrDExtremalityStage76

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityMax
open CollatzConjecture.ThrDExtremalityStage65

theorem cdea_le_max_sandwich_counts_stage76_s2 (delta d a : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : a ≤ d) (ha : 2 ≤ a) (hd2 : 2 ≤ d) (hD : 3 ≤ D)
    (hdelta : 1 ≤ delta)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c) :
    betaA a (betaE 2 (betaD d c (betaC (2 + delta) c 0)))
      ≤ max (betaE 2 (betaD d c (betaC (2 + delta) c (betaA a 0))))
          (max (betaC (2 + delta) c (betaA a (betaE 2 (betaD d c 0))))
            (betaE (2 + a) (betaD (d - a) c
              (betaC (2 + delta + a) c (betaA 0 0)))))
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c := by
  have hsd : 3 ≤ 2 + delta := by omega
  have hX : (1 / 2 : ℝ) ^ a < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hY : (1 / 2 : ℝ) ^ (2 + delta) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hV : (0 : ℝ) < (3 / 2) ^ 2 := by positivity
  have hU1 : (1 : ℝ) ≤ (3 / 2) ^ d := one_le_pow₀ (by norm_num)
  have hWpos : (0 : ℝ) < (3 / 2) ^ 2 * (3 / 2) ^ d := by positivity
  have hVW : (3 / 2 : ℝ) ^ 2 ≤ (3 / 2) ^ 2 * (3 / 2) ^ d :=
    le_mul_of_one_le_right hV.le hU1
  have hhalf : (1 / 2 : ℝ) ^ (2 + delta) ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ (2 + delta) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hsd
      _ = 1 / 8 := by norm_num
  have hzle2 : (3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta)
      ≤ ((3 / 2) ^ 2 * (3 / 2) ^ d) / 8 := by
    have h := mul_le_mul_of_nonneg_left hhalf hWpos.le
    linarith
  have hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d)
      - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta)
      - (3 / 2) ^ 2 := by
    linarith
  have hP : (3 / 2 : ℝ) ≤ (3 / 2) ^ a := by
    calc (3 / 2 : ℝ) = (3 / 2) ^ 1 := by norm_num
      _ ≤ (3 / 2) ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
  have hPXle : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a ≤ 3 / 4 := by
    have heq : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a = (3 / 4) ^ a := by
      rw [← mul_pow]; norm_num
    rw [heq]
    calc (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 3 / 4 := by norm_num
  have hUP : (3 / 2 : ℝ) ^ a ≤ (3 / 2) ^ d :=
    pow_le_pow_right₀ (by norm_num) had
  have hXpos : (0 : ℝ) < (1 / 2) ^ a := by positivity
  have hcore : (3 / 2 : ℝ) ^ a - (1 / 2) ^ a
      < 2 * (3 / 2) ^ d * (1 - (1 / 2) ^ a) := by
    have h1 : (3 / 2 : ℝ) ^ a - (1 / 2) ^ a
        < 2 * (3 / 2) ^ a * (1 - (1 / 2) ^ a) := by
      have hexp : 2 * (3 / 2 : ℝ) ^ a * (1 - (1 / 2) ^ a)
          = 2 * (3 / 2) ^ a - 2 * ((3 / 2) ^ a * (1 / 2) ^ a) := by ring
      linarith [hP, hPXle, hXpos]
    have h2 : 2 * (3 / 2 : ℝ) ^ a * (1 - (1 / 2) ^ a)
        ≤ 2 * (3 / 2) ^ d * (1 - (1 / 2) ^ a) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith : (0:ℝ) ≤ 1 - (1/2)^a)
      linarith
    linarith
  have hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
      - (3 / 2) ^ 2 * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a) := by
    have hmul := mul_lt_mul_of_pos_left hcore hV
    have heq : (3 / 2 : ℝ) ^ 2 * (2 * (3 / 2) ^ d * (1 - (1 / 2) ^ a))
        = 2 * ((3 / 2) ^ 2 * (3 / 2) ^ d) * (1 - (1 / 2) ^ a) := by ring
    linarith
  have hzp8 : (2 : ℝ) ^ a < ((3 / 2) ^ 2 * (3 / 2) ^ d) / 8 := by
    have h := mul_le_mul_of_nonneg_left hhalf hWpos.le
    linarith
  have h8 : 8 * (2 : ℝ) ^ a < (3 / 2) ^ 2 * (3 / 2) ^ d := by linarith
  have hXW : 8 < (1 / 2 : ℝ) ^ a * ((3 / 2) ^ 2 * (3 / 2) ^ d) := by
    have h := mul_lt_mul_of_pos_left h8 hXpos
    have hpow : (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ a = 1 := by
      rw [← mul_pow]; norm_num
    have heq : (1 / 2 : ℝ) ^ a * (8 * (2 : ℝ) ^ a) = 8 := by
      calc (1 / 2 : ℝ) ^ a * (8 * (2 : ℝ) ^ a)
          = 8 * ((1 / 2) ^ a * (2 : ℝ) ^ a) := by ring
        _ = 8 := by rw [hpow]; norm_num
    linarith
  have hU : (9 / 4 : ℝ) ≤ (3 / 2) ^ d := by
    calc (9 / 4 : ℝ) = (3 / 2) ^ 2 := by norm_num
      _ ≤ (3 / 2) ^ d := pow_le_pow_right₀ (by norm_num) hd2
  have hVle : (3 / 2 : ℝ) ^ 2 ≤ 4 / 9 * ((3 / 2) ^ 2 * (3 / 2) ^ d) := by
    have h := mul_le_mul_of_nonneg_left hU hV.le
    linarith
  have hVX : (1 / 2 : ℝ) ^ a * (3 / 2) ^ 2
      ≤ 4 / 9 * ((1 / 2) ^ a * ((3 / 2) ^ 2 * (3 / 2) ^ d)) := by
    have h := mul_le_mul_of_nonneg_left hVle hXpos.le
    linarith
  have hdenL : 0 < 2 * (3 / 2 : ℝ) ^ 2 * (1 / 2) ^ a * (3 / 2) ^ d
      - (3 / 2) ^ 2 * (1 / 2) ^ a - 1 := by
    have heq1 : 2 * (3 / 2 : ℝ) ^ 2 * (1 / 2) ^ a * (3 / 2) ^ d
        = 2 * ((1 / 2) ^ a * ((3 / 2) ^ 2 * (3 / 2) ^ d)) := by ring
    have heq2 : (3 / 2 : ℝ) ^ 2 * (1 / 2) ^ a
        = (1 / 2) ^ a * (3 / 2) ^ 2 := by ring
    linarith
  -- L >= c_M via the exact factorization
  have hsign : 9 * ((3 / 2 : ℝ) ^ a * (1 / 2) ^ a) - 5 * (1 / 2) ^ a - 4 < 0 := by
    have heq : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a = (3 / 4) ^ a := by
      rw [← mul_pow]; norm_num
    by_cases ha2 : a = 2
    · subst ha2
      norm_num [heq]
    · have ha3 : 3 ≤ a := by omega
      have hle : (3 / 4 : ℝ) ^ a ≤ 27 / 64 := by
        calc (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 3 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ha3
          _ = 27 / 64 := by norm_num
      rw [heq]
      linarith [hle, hXpos]
  have hid : (2 - 4 * (1 / 2 : ℝ) ^ a + 2 * (3 / 2) ^ 2 * (1 / 2) ^ a)
        * (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
          - (3 / 2) ^ 2 * ((3 / 2) ^ a - (1 / 2) ^ a))
      - (2 * (3 / 2) ^ 2 * ((3 / 2) ^ a - (1 / 2) ^ a)
          - 4 * (1 - (1 / 2) ^ a))
        * (2 * (3 / 2) ^ 2 * (1 / 2) ^ a * (3 / 2) ^ d
          - (3 / 2) ^ 2 * (1 / 2) ^ a - 1)
      = -(9 * (3 / 2 : ℝ) ^ d - 4)
          * (9 * ((3 / 2) ^ a * (1 / 2) ^ a) - 5 * (1 / 2) ^ a - 4) / 4 := by
    ring
  have hprod : 0 ≤ -(9 * (3 / 2 : ℝ) ^ d - 4)
      * (9 * ((3 / 2) ^ a * (1 / 2) ^ a) - 5 * (1 / 2) ^ a - 4) / 4 := by
    have h := mul_pos (show (0:ℝ) < 9 * (3 / 2) ^ d - 4 by linarith [hU])
      (show (0:ℝ) < -(9 * ((3 / 2) ^ a * (1 / 2) ^ a)
        - 5 * (1 / 2) ^ a - 4) by linarith [hsign])
    linarith
  have hLge : (2 - 4 * (1 / 2 : ℝ) ^ a + 2 * (3 / 2) ^ 2 * (1 / 2) ^ a)
        / (2 * (3 / 2) ^ 2 * (1 / 2) ^ a * (3 / 2) ^ d
          - (3 / 2) ^ 2 * (1 / 2) ^ a - 1)
      ≥ min ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
            + 2 * (3 / 2) ^ 2 - 4)
          / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
            - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta)
            - (3 / 2) ^ 2))
          ((2 * (3 / 2 : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
              - 4 * (1 - (1 / 2) ^ a))
            / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
              - (3 / 2) ^ 2 * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))) := by
    apply le_trans (min_le_right _ _)
    rw [div_le_div_iff₀ hdenM hdenL]
    linarith [hid, hprod]
  have hbeta := cdea_le_max_of_dispatch2 (2 + delta) d 2 a c
    (min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
      ((5 / 2) / (Wstar - 9 / 4)))
    had hX hY hdenA hdenM hdenL hc (Or.inr hLge)
  have hthr := thr_bounds D zstar Wstar hD hWs hzstar hzstar3
  exact ⟨hbeta, hthr.1, hthr.2, hc⟩

#print axioms cdea_le_max_sandwich_counts_stage76_s2
end CollatzConjecture.ThrDExtremalityStage76
