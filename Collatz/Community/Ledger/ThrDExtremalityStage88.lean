import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage87

/-! Stage 88 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): sharpness window, completion against the goal
partners.  Stage 87 showed that on the nonempty window
(L, thr_D), L = 18 / (18U - 17), U = (3/2)^(1+t), the extremal
CDEA block (r = 3, s = 2, a = 1, delta = D, k = 3 + t) strictly
beats its ACDE and DEAC partners at s' = 2.  Here we add the
remaining goal partners: EACD at s' = 2 and ACDE / DEAC / EACD
at s' = 3 (= r), via closed-form difference identities.  Hence
on (L, thr_D) the extremal block strictly beats all six goal
partners (s' in {s, r}), so the sandwich threshold thr_D cannot
be lowered for this tuple.  Sharpness against s' = 0, 1 (not
goal partners) and the limsup/liminf asymptotics are NOT
established here. -/

namespace CollatzConjecture.ThrDExtremalityStage88

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage85
open CollatzConjecture.ThrDExtremalityStage86
open CollatzConjecture.ThrDExtremalityStage87

/-- A linear function positive at L with positive slope is
positive at every c > L. -/
theorem pos_of_gt_L {a b L c : ℝ} (hb : 0 < b) (hc : L < c)
    (h : 0 < a + b * L) : 0 < a + b * c := by
  nlinarith [mul_pos hb (sub_pos.mpr hc)]

/-- Closed-form difference between the extremal CDEA block and
its EACD partner at s' = 2. -/
theorem extremal_sub_eacd (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaEACD (D + 2) (t + 1) 2 1 c
      = (18 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2) - 18
          + (2 * (3 / 2 : ℝ) ^ (t + 1)
              - 1 - (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2)) * c)
        / 8 := by
  rw [betaCDEA_eq, betaEACD_eq, betaA_closed, betaE_closed,
    betaD_closed, betaC_closed, betaD_closed, betaC_closed,
    betaA_closed, betaE_closed]
  ring

/-- Closed-form difference between the extremal CDEA block and
its ACDE partner at s' = 3; the root in c is c_M. -/
theorem extremal_sub_acde_r (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaACDE (D + 3) t 3 0 c
      = (10 - 9 * ((3 / 2 : ℝ) ^ (t + 1) - 1) * c) / 4 := by
  rw [betaCDEA_eq, betaACDE_eq, betaA_closed, betaE_closed,
    betaD_closed, betaC_closed, betaE_closed, betaD_closed,
    betaC_closed, betaA_closed]
  ring

/-- Closed-form difference between the extremal CDEA block and
its DEAC partner at s' = 3. -/
theorem extremal_sub_deac_r (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaDEAC (D + 3) t 3 0 c
      = (19 * (1 / 2 : ℝ) ^ (D + 2) - 18) / 8
          + (36 * (3 / 2 : ℝ) ^ (t + 1)
              - 36 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2)
              + 35 * (1 / 2) ^ (D + 2) - 34) / 16 * c := by
  rw [betaCDEA_eq, betaDEAC_eq, betaA_closed, betaE_closed,
    betaD_closed, betaC_closed, betaC_closed, betaA_closed,
    betaE_closed, betaD_closed]
  ring

/-- Closed-form difference between the extremal CDEA block and
its EACD partner at s' = 3. -/
theorem extremal_sub_eacd_r (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaEACD (D + 3) t 3 0 c
      = (19 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2) - 27) / 12
          + (22 * (3 / 2 : ℝ) ^ (t + 1)
              - 19 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2)
              - 3) / 24 * c := by
  rw [betaCDEA_eq, betaEACD_eq, betaA_closed, betaE_closed,
    betaD_closed, betaC_closed, betaD_closed, betaC_closed,
    betaA_closed, betaE_closed]
  ring


/-- Value of the EACD (s' = 2) difference numerator at c = L. -/
theorem eacd_at_L (U Y : ℝ) (hden : (0 : ℝ) < 18 * U - 17) :
    18 * U * Y - 18 + (2 * U - 1 - U * Y) * (18 / (18 * U - 17))
      = 36 * (U - 1) * (9 * (U * Y) - 8) / (18 * U - 17) := by
  field_simp [hden.ne']
  ring

/-- Value of the DEAC (s' = 3) difference at c = L. -/
theorem deac_r_at_L (U Y : ℝ) (hden : (0 : ℝ) < 18 * U - 17) :
    (19 * Y - 18) / 8
        + (36 * U - 36 * U * Y + 35 * Y - 34) / 16
          * (18 / (18 * U - 17))
      = Y * (9 * U - 4) / (4 * (18 * U - 17)) := by
  field_simp [hden.ne']
  ring

/-- Value of the EACD (s' = 3) difference at c = L. -/
theorem eacd_r_at_L (U Y : ℝ) (hden : (0 : ℝ) < 18 * U - 17) :
    (19 * U * Y - 27) / 12
        + (22 * U - 19 * U * Y - 3) / 24
          * (18 / (18 * U - 17))
      = (171 * U ^ 2 * Y - 247 * U * Y - 144 * U + 216)
        / (6 * (18 * U - 17)) := by
  have h : (18 * U - 17 : ℝ) ≠ 0 := hden.ne'
  have hinv : (18 * U - 17) * (18 * U - 17)⁻¹ = 1 := mul_inv_cancel₀ h
  field_simp [h]
  linear_combination -(2736 * U * Y - 3888) * hinv


/-- Numerator of the EACD (s' = 3) difference at c = L is
positive under the window bounds on U and U * Y. -/
theorem eacd_r_num_pos (U Y : ℝ) (hUpos : (0 : ℝ) < U)
    (hUYgt : (8 : ℝ) / 9 < U * Y) (hUYle : U * Y ≤ 4 / 3)
    (hUbig : (256 : ℝ) / 9 < U) :
    0 < 171 * U ^ 2 * Y - 247 * U * Y - 144 * U + 216 := by
  have h1 : 152 * U < 171 * U ^ 2 * Y := by
    have h2 : U * (8 / 9) < U * (U * Y) :=
      mul_lt_mul_of_pos_left hUYgt hUpos
    nlinarith
  nlinarith

/-- Sharpness against all goal partners: for every D ≥ 3, with
t the unique index giving zstar in (2, 3] and
L = 18 / (18 * (3/2)^(1+t) - 17), we have L < thr_D, and for
every c in (L, thr_D) the extremal CDEA block (counts
g = D + 2, d = t + 1, e = 2, a = 1) strictly beats all six
goal partners ACDE / DEAC / EACD at s' = 2 and at s' = 3. -/
theorem exists_sharp_window_all (D : ℕ) (hD : 3 ≤ D) :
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
          betaACDE (D + 2) (t + 1) 2 1 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaDEAC (D + 2) (t + 1) 2 1 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaEACD (D + 2) (t + 1) 2 1 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaACDE (D + 3) t 3 0 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaDEAC (D + 3) t 3 0 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaEACD (D + 3) t 3 0 c
              < betaCDEA (D + 2) (t + 1) 2 1 c := by
  obtain ⟨t, hz2, hz3, hLthr, hwin⟩ := exists_sharp_window D hD
  set U : ℝ := (3 / 2) ^ (1 + t) with hUdef
  set z : ℝ := (9 / 4) * U / 2 ^ (D + 2) with hzdef
  set Y : ℝ := (1 / 2) ^ (D + 2) with hYdef
  have hpow : (32 : ℝ) ≤ 2 ^ (D + 2) := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (D + 2) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
  have hpowpos : (0 : ℝ) < 2 ^ (D + 2) := by positivity
  have hUpos : (0 : ℝ) < U := by positivity
  have hYpos : (0 : ℝ) < Y := by positivity
  have hW : z * 2 ^ (D + 2) = (9 / 4) * U := by
    rw [hzdef]; field_simp
  have hUbig : (256 : ℝ) / 9 < U := by
    nlinarith [hz2, hpow, hW,
      mul_lt_mul_of_pos_left hz2 hpowpos]
  have hUY : U * Y = 4 * z / 9 := by
    have hhalf : Y = 1 / 2 ^ (D + 2) := by
      rw [hYdef, div_pow]; norm_num
    rw [hhalf, hzdef]
    field_simp
  have hUYgt : (8 : ℝ) / 9 < U * Y := by rw [hUY]; linarith
  have hUYle : U * Y ≤ 4 / 3 := by rw [hUY]; linarith
  have hUpow : (3 / 2 : ℝ) ^ (t + 1) = U := by
    rw [hUdef, Nat.add_comm]
  have hcM : (5 / 2) / ((z * 2 ^ (D + 2)) - 9 / 4)
      = (5 / 2) / ((9 / 4) * U - 9 / 4) := by rw [hW]
  refine ⟨t, hz2, hz3, hLthr, fun c hcL hcthr => ?_⟩
  obtain ⟨hdeac, hacde⟩ := hwin c hcL hcthr
  have hcM' : c < (5 / 2) / ((9 / 4) * U - 9 / 4) := by
    have h := lt_of_lt_of_le hcthr (min_le_right _ _)
    rwa [hcM] at h
  have hden : (0 : ℝ) < 18 * U - 17 := by linarith
  have hcL' : 18 / (18 * U - 17) < c := hcL
  refine ⟨hacde, hdeac, ?_, ?_, ?_, ?_⟩
  · -- EACD at s' = 2
    have hdiff := extremal_sub_eacd D t c
    rw [hUpow, ← hYdef] at hdiff
    have hpos : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
        - betaEACD (D + 2) (t + 1) 2 1 c := by
      rw [hdiff]
      apply div_pos _ (by norm_num)
      have h := pos_of_gt_L (a := 18 * U * Y - 18)
        (b := 2 * U - 1 - U * Y) (L := 18 / (18 * U - 17))
        (by linarith) hcL' ?_
      · exact h
      · rw [eacd_at_L U Y hden]
        apply div_pos _ hden
        nlinarith [hUYgt, hUbig]
    linarith
  · -- ACDE at s' = 3, root c_M
    have hdiff := extremal_sub_acde_r D t c
    rw [hUpow] at hdiff
    have hpos : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
        - betaACDE (D + 3) t 3 0 c := by
      rw [hdiff]
      apply div_pos _ (by norm_num)
      have hden2 : (0 : ℝ) < (9 / 4) * U - 9 / 4 := by linarith
      have h := (lt_div_iff₀ hden2).mp hcM'
      nlinarith
    linarith
  · -- DEAC at s' = 3
    have hdiff := extremal_sub_deac_r D t c
    rw [hUpow, ← hYdef] at hdiff
    have hpos : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
        - betaDEAC (D + 3) t 3 0 c := by
      rw [hdiff]
      have h := pos_of_gt_L (a := (19 * Y - 18) / 8)
        (b := (36 * U - 36 * U * Y + 35 * Y - 34) / 16)
        (L := 18 / (18 * U - 17)) (by nlinarith [hUYle, hYpos])
        hcL' ?_
      · exact h
      · rw [deac_r_at_L U Y hden]
        exact div_pos (mul_pos hYpos (by linarith)) (by linarith)
    linarith
  · -- EACD at s' = 3
    have hdiff := extremal_sub_eacd_r D t c
    rw [hUpow, ← hYdef] at hdiff
    have hpos : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
        - betaEACD (D + 3) t 3 0 c := by
      rw [hdiff]
      have h := pos_of_gt_L (a := (19 * U * Y - 27) / 12)
        (b := (22 * U - 19 * U * Y - 3) / 24)
        (L := 18 / (18 * U - 17)) (by nlinarith [hUYle])
        hcL' ?_
      · exact h
      · rw [eacd_r_at_L U Y hden]
        exact div_pos (eacd_r_num_pos U Y hUpos hUYgt hUYle hUbig)
          (by linarith)
    linarith

#print axioms pos_of_gt_L
#print axioms extremal_sub_eacd
#print axioms extremal_sub_acde_r
#print axioms extremal_sub_deac_r
#print axioms extremal_sub_eacd_r
#print axioms eacd_at_L
#print axioms deac_r_at_L
#print axioms eacd_r_at_L
#print axioms eacd_r_num_pos
#print axioms exists_sharp_window_all
end CollatzConjecture.ThrDExtremalityStage88
