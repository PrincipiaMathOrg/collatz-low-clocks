import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage79

/-! Stage 80 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): the remaining case s <= 1, via the L-branch of
dispatch2, as in stage 76.  With V = (3/2)^s <= 3/2, U = (3/2)^d,
P = (3/2)^a, X = (1/2)^a, the L-root and the M-root satisfy
  Ln * Md - Mn * Ld = -4 * (V * U - 1) * (V * X * (P - 1) - (1 - X)).
For a >= 1 and s <= 1, V * X * (P - 1) <= 1 - X (cases a = 1,
a = 2, a >= 3), and V * U > 1, so L >= c_M >= min(c_A, c_M):
dispatch2's right branch applies at any c >= thr, with no
lattice hypothesis.  The case a = 0 is equality with the first
partner.  Together with stage 79 this covers all s at
delta >= D >= 3 (under the z_paper > 2^a hypothesis hzp).
Remaining: full part-goal assembly (r, k, counts) and
extremality, which is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage80

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityMax
open CollatzConjecture.ThrDExtremalityStage65

theorem cdea_le_max_sandwich_counts_stage80 (s delta d a : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : a ≤ d) (hs : s ≤ 1)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : D ≤ delta)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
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
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨?_, hthr.1, hthr.2, hc⟩
    exact le_max_left _ _
  · have ha : 1 ≤ a := by omega
    have hsd : 3 ≤ s + delta := by omega
    have hX : (1 / 2 : ℝ) ^ a < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hY : (1 / 2 : ℝ) ^ (s + delta) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hV : (0 : ℝ) < (3 / 2) ^ s := by positivity
    have hVle : (3 / 2 : ℝ) ^ s ≤ 3 / 2 := by
      calc (3 / 2 : ℝ) ^ s ≤ (3 / 2) ^ 1 :=
            pow_le_pow_right₀ (by norm_num) hs
        _ = 3 / 2 := by norm_num
    have hU1 : (1 : ℝ) ≤ (3 / 2) ^ d := one_le_pow₀ (by norm_num)
    have hWpos : (0 : ℝ) < (3 / 2) ^ s * (3 / 2) ^ d := by positivity
    have hVW : (3 / 2 : ℝ) ^ s ≤ (3 / 2) ^ s * (3 / 2) ^ d :=
      le_mul_of_one_le_right hV.le hU1
    have hhalf : (1 / 2 : ℝ) ^ (s + delta) ≤ 1 / 8 := by
      calc (1 / 2 : ℝ) ^ (s + delta) ≤ (1 / 2) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hsd
        _ = 1 / 8 := by norm_num
    have hzle2 : (3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta)
        ≤ ((3 / 2) ^ s * (3 / 2) ^ d) / 8 := by
      have h := mul_le_mul_of_nonneg_left hhalf hWpos.le
      linarith
    have hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d)
        - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta)
        - (3 / 2) ^ s := by
      linarith
    have hP : (3 / 2 : ℝ) ≤ (3 / 2) ^ a := by
      calc (3 / 2 : ℝ) = (3 / 2) ^ 1 := by norm_num
        _ ≤ (3 / 2) ^ a := pow_le_pow_right₀ (by norm_num) ha
    have hPXle : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a ≤ 3 / 4 := by
      have heq : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a = (3 / 4) ^ a := by
        rw [← mul_pow]; norm_num
      rw [heq]
      calc (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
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
    have hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
        - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a) := by
      have hmul := mul_lt_mul_of_pos_left hcore hV
      have heq : (3 / 2 : ℝ) ^ s * (2 * (3 / 2) ^ d * (1 - (1 / 2) ^ a))
          = 2 * ((3 / 2) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a) := by ring
      linarith
    have hzp8 : (2 : ℝ) ^ a < ((3 / 2) ^ s * (3 / 2) ^ d) / 8 := by
      have h := mul_le_mul_of_nonneg_left hhalf hWpos.le
      linarith
    have h8 : 8 * (2 : ℝ) ^ a < (3 / 2) ^ s * (3 / 2) ^ d := by linarith
    have hXW : 8 < (1 / 2 : ℝ) ^ a * ((3 / 2) ^ s * (3 / 2) ^ d) := by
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
    have hVleW : (3 / 2 : ℝ) ^ s
        ≤ 4 / 9 * ((3 / 2) ^ s * (3 / 2) ^ d) := by
      have h := mul_le_mul_of_nonneg_left hU hV.le
      linarith
    have hVX : (1 / 2 : ℝ) ^ a * (3 / 2) ^ s
        ≤ 4 / 9 * ((1 / 2) ^ a * ((3 / 2) ^ s * (3 / 2) ^ d)) := by
      have h := mul_le_mul_of_nonneg_left hVleW hXpos.le
      linarith
    have hdenL : 0 < 2 * (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
        - (3 / 2) ^ s * (1 / 2) ^ a - 1 := by
      have heq1 : 2 * (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
          = 2 * ((1 / 2) ^ a * ((3 / 2) ^ s * (3 / 2) ^ d)) := by ring
      have heq2 : (3 / 2 : ℝ) ^ s * (1 / 2) ^ a
          = (1 / 2) ^ a * (3 / 2) ^ s := by ring
      linarith
    -- V * X * (P - 1) <= 1 - X for s <= 1, a >= 1
    have hsign : (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * ((3 / 2) ^ a - 1)
        ≤ 1 - (1 / 2) ^ a := by
      have heqPX : (3 / 2 : ℝ) ^ a * (1 / 2) ^ a = (3 / 4) ^ a := by
        rw [← mul_pow]; norm_num
      have hexp : (3 / 2 : ℝ) ^ s * (1 / 2) ^ a * ((3 / 2) ^ a - 1)
          = (3 / 2) ^ s * ((3 / 4) ^ a - (1 / 2) ^ a) := by
        rw [← heqPX]; ring
      rw [hexp]
      have hdiff : (0:ℝ) ≤ (3 / 4) ^ a - (1 / 2) ^ a := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2)
          (by norm_num : (1:ℝ) / 2 ≤ 3 / 4) a
        linarith
      have hmul : (3 / 2 : ℝ) ^ s * ((3 / 4) ^ a - (1 / 2) ^ a)
          ≤ 3 / 2 * ((3 / 4) ^ a - (1 / 2) ^ a) :=
        mul_le_mul_of_nonneg_right hVle hdiff
      by_cases ha1 : a = 1
      · subst ha1
        norm_num at hmul ⊢
        linarith
      · by_cases ha2 : a = 2
        · subst ha2
          norm_num at hmul ⊢
          linarith
        · have ha3 : 3 ≤ a := by omega
          have hle : (3 / 4 : ℝ) ^ a ≤ 27 / 64 := by
            calc (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 3 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) ha3
              _ = 27 / 64 := by norm_num
          have hXle : (1 / 2 : ℝ) ^ a ≤ 1 / 8 := by
            calc (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ 3 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) ha3
              _ = 1 / 8 := by norm_num
          linarith [hmul, hle, hXle, hXpos]
    have hid : (2 - 4 * (1 / 2 : ℝ) ^ a + 2 * (3 / 2) ^ s * (1 / 2) ^ a)
          * (2 * ((3 / 2) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
            - (3 / 2) ^ s * ((3 / 2) ^ a - (1 / 2) ^ a))
        - (2 * (3 / 2) ^ s * ((3 / 2) ^ a - (1 / 2) ^ a)
            - 4 * (1 - (1 / 2) ^ a))
          * (2 * (3 / 2) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
            - (3 / 2) ^ s * (1 / 2) ^ a - 1)
        = -4 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d - 1)
            * ((3 / 2) ^ s * (1 / 2) ^ a * ((3 / 2) ^ a - 1)
              - (1 - (1 / 2) ^ a)) := by
      ring
    have hW1 : (1:ℝ) < (3 / 2) ^ s * (3 / 2) ^ d := by
      have h1 : (1:ℝ) ≤ (3 / 2) ^ s := one_le_pow₀ (by norm_num)
      nlinarith [hU, hV, h1]
    have hprod : 0 ≤ -4 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d - 1)
        * ((3 / 2) ^ s * (1 / 2) ^ a * ((3 / 2) ^ a - 1)
          - (1 - (1 / 2) ^ a)) := by
      have h := mul_nonneg (show (0:ℝ) ≤ 4 * ((3 / 2) ^ s * (3 / 2) ^ d - 1)
          by linarith [hW1])
        (show (0:ℝ) ≤ -((3 / 2) ^ s * (1 / 2) ^ a * ((3 / 2) ^ a - 1)
          - (1 - (1 / 2) ^ a)) by linarith [hsign])
      linarith
    have hLge : (2 - 4 * (1 / 2 : ℝ) ^ a + 2 * (3 / 2) ^ s * (1 / 2) ^ a)
          / (2 * (3 / 2) ^ s * (1 / 2) ^ a * (3 / 2) ^ d
            - (3 / 2) ^ s * (1 / 2) ^ a - 1)
        ≥ min ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta))
              + 2 * (3 / 2) ^ s - 4)
            / (2 * ((3 / 2) ^ s * (3 / 2) ^ d)
              - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ (s + delta)
              - (3 / 2) ^ s))
            ((2 * (3 / 2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
                - 4 * (1 - (1 / 2) ^ a))
              / (2 * ((3 / 2) ^ s * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
                - (3 / 2) ^ s * ((3 / 2) ^ a - (1 / 2) ^ a))) := by
      apply le_trans (min_le_right _ _)
      rw [div_le_div_iff₀ hdenM hdenL]
      linarith [hid, hprod]
    have hbeta := cdea_le_max_of_dispatch2 (s + delta) d s a c
      (min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
        ((5 / 2) / (Wstar - 9 / 4)))
      had hX hY hdenA hdenM hdenL hc (Or.inr hLge)
    exact ⟨hbeta, hthr.1, hthr.2, hc⟩

#print axioms cdea_le_max_sandwich_counts_stage80
end CollatzConjecture.ThrDExtremalityStage80
