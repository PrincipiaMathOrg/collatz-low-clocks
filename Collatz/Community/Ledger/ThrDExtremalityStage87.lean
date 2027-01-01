import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage86

/-! Stage 87 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): sharpness window, first slice.  For the extremal
tuple r = 3, s = 2, a = 1, delta = D, k = 3 + t (so d = 1 + t),
with U = (3/2)^(1+t) and L = 18 / (18U - 17) the DEAC root, we
prove L < thr_D (both c_A and c_M exceed L, by the exact
factorizations (36U - 16)(z - 2) > 0 and 18U > 8), and that on
the nonempty window (L, thr_D) the extremal CDEA block strictly
beats its ACDE and DEAC partners at s' = 2, via closed-form
difference identities.  Sharpness against the remaining partners
(s' = 0, 1, 3 and EACD) and the limsup/liminf asymptotics are
NOT established here. -/

namespace CollatzConjecture.ThrDExtremalityStage87

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage85
open CollatzConjecture.ThrDExtremalityStage86

/-- The DEAC root L lies below c_A: cross-multiplying, the
difference of the two sides is (36U - 16)(z - 2) > 0. -/
theorem sharp_L_lt_cA (U z : ℝ) (hU : 2 < U) (hz : 2 < z)
    (hz3 : z ≤ 3) :
    18 / (18 * U - 17)
      < (2 * z + 1 / 2) / ((9 / 2) * U - z - 9 / 4) := by
  have h1 : (0 : ℝ) < 18 * U - 17 := by linarith
  have h2 : (0 : ℝ) < (9 / 2) * U - z - 9 / 4 := by linarith
  rw [div_lt_iff₀ h1, div_mul_eq_mul_div, lt_div_iff₀ h2]
  nlinarith [mul_pos (show (0 : ℝ) < 36 * U - 16 by linarith)
    (show (0 : ℝ) < z - 2 by linarith)]

/-- The DEAC root L lies below c_M = (5/2) / ((9/4)U - 9/4)
whenever U > 4/9. -/
theorem sharp_L_lt_cM (U : ℝ) (hU : 2 < U) :
    18 / (18 * U - 17) < (5 / 2) / ((9 / 4) * U - 9 / 4) := by
  have h1 : (0 : ℝ) < 18 * U - 17 := by linarith
  have h2 : (0 : ℝ) < (9 / 4) * U - 9 / 4 := by linarith
  rw [div_lt_iff₀ h1, div_mul_eq_mul_div, lt_div_iff₀ h2]
  linarith

/-- Closed-form difference between the extremal CDEA block and
its DEAC partner at s' = 2; the root in c is L. -/
theorem extremal_sub_deac (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaDEAC (D + 2) (t + 1) 2 1 c
      = (1 - (1 / 2 : ℝ) ^ (D + 2))
          * ((18 * (3 / 2 : ℝ) ^ (t + 1) - 17) * c - 18) / 8 := by
  rw [betaCDEA_eq, betaDEAC_eq, betaA_closed, betaE_closed,
    betaD_closed, betaC_closed, betaC_closed, betaA_closed,
    betaE_closed, betaD_closed]
  ring

/-- Closed-form difference between the extremal CDEA block and
its ACDE partner at s' = 2; the root in c is c_A. -/
theorem extremal_sub_acde (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaACDE (D + 2) (t + 1) 2 1 c
      = 1 / 4 + (9 / 4) * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2)
          - (9 / 8) * (2 * (3 / 2 : ℝ) ^ (t + 1)
              - (3 / 2) ^ (t + 1) * (1 / 2) ^ (D + 2) - 1) * c := by
  rw [betaCDEA_eq, betaACDE_eq, betaA_closed, betaE_closed,
    betaD_closed, betaC_closed, betaE_closed, betaD_closed,
    betaC_closed, betaA_closed]
  ring

/-- Sharpness window: for every D ≥ 3, with t the unique index
giving zstar in (2, 3], U = (3/2)^(1+t) and L = 18/(18U - 17),
we have L < thr_D, and for every c in (L, thr_D) the extremal
CDEA block (counts g = D + 2, d = t + 1, e = 2, a = 1) strictly
beats its ACDE and DEAC partners at s' = 2. -/
theorem exists_sharp_window (D : ℕ) (hD : 3 ≤ D) :
    ∃ t : ℕ,
      2 < (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2)
      ∧ (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2) ≤ 3
      ∧ 18 / (18 * (3 / 2 : ℝ) ^ (1 + t) - 17)
          < min ((2 * ((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                + 1 / 2)
              / (2 * (((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                  * 2 ^ (D + 2))
                - ((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                - 9 / 4))
            ((5 / 2)
              / ((((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                  * 2 ^ (D + 2)) - 9 / 4))
      ∧ ∀ c : ℝ,
          18 / (18 * (3 / 2 : ℝ) ^ (1 + t) - 17) < c →
          c < min ((2 * ((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                + 1 / 2)
              / (2 * (((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                  * 2 ^ (D + 2))
                - ((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                - 9 / 4))
            ((5 / 2)
              / ((((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                  * 2 ^ (D + 2)) - 9 / 4)) →
          betaDEAC (D + 2) (t + 1) 2 1 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaACDE (D + 2) (t + 1) 2 1 c
              < betaCDEA (D + 2) (t + 1) 2 1 c := by
  obtain ⟨t, hz2, hz3, -, -, -, -⟩ := exists_thr_sprime_partner D hD
  set U : ℝ := (3 / 2) ^ (1 + t) with hUdef
  set z : ℝ := (9 / 4) * U / 2 ^ (D + 2) with hzdef
  have hpow : (32 : ℝ) ≤ 2 ^ (D + 2) := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (D + 2) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
  have hpowpos : (0 : ℝ) < 2 ^ (D + 2) := by positivity
  have hUpos : (0 : ℝ) < U := by positivity
  have hW : z * 2 ^ (D + 2) = (9 / 4) * U := by
    rw [hzdef]; field_simp
  have hU2 : 2 < U := by
    have h : (9 / 4) * U = z * 2 ^ (D + 2) := hW.symm
    nlinarith [hz2, hpow, hUpos,
      mul_pos (show (0 : ℝ) < z - 2 by linarith)
        (show (0 : ℝ) < 2 ^ (D + 2) - 31 by linarith)]
  have hY : (1 / 2 : ℝ) ^ (D + 2) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hUY : U * (1 / 2 : ℝ) ^ (D + 2) = 4 * z / 9 := by
    have hhalf : (1 / 2 : ℝ) ^ (D + 2) = 1 / 2 ^ (D + 2) := by
      rw [div_pow]; norm_num
    rw [hhalf, hzdef]
    field_simp
  have hcA : (2 * z + 1 / 2) / (2 * (z * 2 ^ (D + 2)) - z - 9 / 4)
      = (2 * z + 1 / 2) / ((9 / 2) * U - z - 9 / 4) := by
    rw [hW]; ring_nf
  have hcM : (5 / 2) / ((z * 2 ^ (D + 2)) - 9 / 4)
      = (5 / 2) / ((9 / 4) * U - 9 / 4) := by rw [hW]
  refine ⟨t, hz2, hz3, ?_, fun c hcL hcthr => ?_⟩
  · rw [hcA, hcM]
    exact lt_min (sharp_L_lt_cA U z hU2 hz2 hz3) (sharp_L_lt_cM U hU2)
  · rw [hcA, hcM] at hcthr
    have hcA' : c < (2 * z + 1 / 2) / ((9 / 2) * U - z - 9 / 4) :=
      lt_of_lt_of_le hcthr (min_le_left _ _)
    constructor
    · have hdiff := extremal_sub_deac D t c
      have hden : (0 : ℝ) < 18 * U - 17 := by linarith
      have hc18 : 18 < (18 * U - 17) * c := by
        have h := (div_lt_iff₀ hden).mp hcL
        linarith
      have hUpow : (3 / 2 : ℝ) ^ (t + 1) = U := by
        rw [hUdef, Nat.add_comm]
      rw [hUpow] at hdiff
      have : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
          - betaDEAC (D + 2) (t + 1) 2 1 c := by
        rw [hdiff]
        apply div_pos _ (by norm_num)
        exact mul_pos (by linarith) (by linarith)
      linarith
    · have hdiff := extremal_sub_acde D t c
      have hUpow : (3 / 2 : ℝ) ^ (t + 1) = U := by
        rw [hUdef, Nat.add_comm]
      rw [hUpow] at hdiff
      set coeff : ℝ := (9 / 8) * (2 * U - U * (1 / 2) ^ (D + 2) - 1)
        with hcoeff
      have hcoeffpos : 0 < coeff := by
        rw [hcoeff, hUY]
        nlinarith [hz2, hz3, hU2]
      have hden : (9 / 2) * U - z - 9 / 4 = 2 * coeff := by
        rw [hcoeff, hUY]; ring
      have hroot : coeff * ((2 * z + 1 / 2)
          / ((9 / 2) * U - z - 9 / 4)) = z + 1 / 4 := by
        rw [hden]
        field_simp
        ring
      have hconst : 1 / 4 + (9 / 4) * U * (1 / 2) ^ (D + 2)
          = z + 1 / 4 := by
        have h := hUY
        linarith
      have : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
          - betaACDE (D + 2) (t + 1) 2 1 c := by
        rw [hdiff, hconst]
        have hmul := mul_lt_mul_of_pos_left hcA' hcoeffpos
        rw [hroot] at hmul
        linarith
      linarith

#print axioms sharp_L_lt_cA
#print axioms sharp_L_lt_cM
#print axioms extremal_sub_deac
#print axioms extremal_sub_acde
#print axioms exists_sharp_window
end CollatzConjecture.ThrDExtremalityStage87
