import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage88

/-! Stage 89 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): sharpness window, completion against all
s' partners.  Stage 88 showed that on the nonempty window
(L, thr_D), L = 18 / (18U - 17), U = (3/2)^(1+t), the extremal
CDEA block (r = 3, s = 2, a = 1, delta = D, k = 3 + t) strictly
beats its ACDE / DEAC / EACD partners at s' = 2 and s' = 3.
Here we add the remaining partners at s' = 0 and s' = 1, via
closed-form difference identities.  The DEAC differences have
positive slope in c and are positive at c = L; the ACDE / EACD
differences have negative slope and are positive at the upper
bound c = 2 / U (which exceeds thr_D).  Hence on (L, thr_D)
the extremal block strictly beats all twelve partners
s' in {0, 1, 2, 3}, so the sandwich threshold thr_D cannot be
lowered for this tuple against any s' partner.  The
limsup/liminf asymptotics are NOT established here. -/

namespace CollatzConjecture.ThrDExtremalityStage89

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage85
open CollatzConjecture.ThrDExtremalityStage86
open CollatzConjecture.ThrDExtremalityStage87
open CollatzConjecture.ThrDExtremalityStage88

set_option maxHeartbeats 800000

/-- A linear function positive at an upper bound with negative
slope is positive at every c below that bound. -/
theorem pos_of_lt_upper {a b C0 c : ℝ} (hb : b < 0) (hc : c < C0)
    (h : 0 < a + b * C0) : 0 < a + b * c := by
  nlinarith [mul_pos (neg_pos.mpr hb) (sub_pos.mpr hc)]

/-- Closed-form difference between the extremal CDEA block and
its ACDE partner at s' = 0. -/
theorem extremal_sub_acde0 (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaACDE D (t + 3) 0 3 c
      = 9 * (7 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2) - 1) / 4
        + (63 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2)
            - 18 * (3 / 2 : ℝ) ^ (t + 1) - 1) / 8 * c := by
  have h32 : (3 / 2 : ℝ) ^ (t + 3) = (9 / 4) * (3 / 2) ^ (t + 1) := by
    rw [show t + 3 = (t + 1) + 2 by omega, pow_add]; ring
  have h12 : (1 / 2 : ℝ) ^ D = 4 * (1 / 2) ^ (D + 2) := by
    rw [show D + 2 = D + 2 from rfl, pow_add]; ring
  rw [betaCDEA_eq, betaACDE_eq]
  simp only [betaA_closed, betaE_closed, betaD_closed, betaC_closed]
  rw [h32, h12]
  ring

/-- Closed-form difference between the extremal CDEA block and
its EACD partner at s' = 0; same closed form as ACDE at s' = 0. -/
theorem extremal_sub_eacd0 (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaEACD D (t + 3) 0 3 c
      = 9 * (7 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2) - 1) / 4
        + (63 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2)
            - 18 * (3 / 2 : ℝ) ^ (t + 1) - 1) / 8 * c := by
  have h32 : (3 / 2 : ℝ) ^ (t + 3) = (9 / 4) * (3 / 2) ^ (t + 1) := by
    rw [show t + 3 = (t + 1) + 2 by omega, pow_add]; ring
  have h12 : (1 / 2 : ℝ) ^ D = 4 * (1 / 2) ^ (D + 2) := by
    rw [pow_add]; ring
  rw [betaCDEA_eq, betaEACD_eq]
  simp only [betaA_closed, betaE_closed, betaD_closed, betaC_closed]
  rw [h32, h12]
  ring

/-- Closed-form difference between the extremal CDEA block and
its DEAC partner at s' = 0. -/
theorem extremal_sub_deac0 (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaDEAC D (t + 3) 0 3 c
      = (28 * (1 / 2 : ℝ) ^ (D + 2) - 9) / 4
        + (18 * (3 / 2 : ℝ) ^ (t + 1)
            - 18 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2)
            + 36 * (1 / 2) ^ (D + 2) - 17) / 8 * c := by
  have h32 : (3 / 2 : ℝ) ^ (t + 3) = (9 / 4) * (3 / 2) ^ (t + 1) := by
    rw [show t + 3 = (t + 1) + 2 by omega, pow_add]; ring
  have h12 : (1 / 2 : ℝ) ^ D = 4 * (1 / 2) ^ (D + 2) := by
    rw [pow_add]; ring
  rw [betaCDEA_eq, betaDEAC_eq]
  simp only [betaA_closed, betaE_closed, betaD_closed, betaC_closed]
  rw [h32, h12]
  ring

/-- Closed-form difference between the extremal CDEA block and
its ACDE partner at s' = 1. -/
theorem extremal_sub_acde1 (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaACDE (D + 1) (t + 2) 1 2 c
      = (27 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2) - 5) / 4
        + 3 * (9 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2)
            - 6 * (3 / 2 : ℝ) ^ (t + 1) + 1) / 8 * c := by
  have h32 : (3 / 2 : ℝ) ^ (t + 2) = (3 / 2) * (3 / 2) ^ (t + 1) := by
    rw [show t + 2 = (t + 1) + 1 by omega, pow_add]; ring
  have h12 : (1 / 2 : ℝ) ^ (D + 1) = 2 * (1 / 2) ^ (D + 2) := by
    rw [show D + 2 = (D + 1) + 1 by omega, pow_add]; ring
  rw [betaCDEA_eq, betaACDE_eq]
  simp only [betaA_closed, betaE_closed, betaD_closed, betaC_closed]
  rw [h32, h12]
  ring

/-- Closed-form difference between the extremal CDEA block and
its DEAC partner at s' = 1. -/
theorem extremal_sub_deac1 (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaDEAC (D + 1) (t + 2) 1 2 c
      = (14 * (1 / 2 : ℝ) ^ (D + 2) - 9) / 4
        + (18 * (3 / 2 : ℝ) ^ (t + 1)
            - 18 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2)
            + 22 * (1 / 2) ^ (D + 2) - 17) / 8 * c := by
  have h32 : (3 / 2 : ℝ) ^ (t + 2) = (3 / 2) * (3 / 2) ^ (t + 1) := by
    rw [show t + 2 = (t + 1) + 1 by omega, pow_add]; ring
  have h12 : (1 / 2 : ℝ) ^ (D + 1) = 2 * (1 / 2) ^ (D + 2) := by
    rw [show D + 2 = (D + 1) + 1 by omega, pow_add]; ring
  rw [betaCDEA_eq, betaDEAC_eq]
  simp only [betaA_closed, betaE_closed, betaD_closed, betaC_closed]
  rw [h32, h12]
  ring

/-- Closed-form difference between the extremal CDEA block and
its EACD partner at s' = 1. -/
theorem extremal_sub_eacd1 (D t : ℕ) (c : ℝ) :
    betaCDEA (D + 2) (t + 1) 2 1 c
        - betaEACD (D + 1) (t + 2) 1 2 c
      = 3 * (7 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2) - 3) / 4
        + (15 * (3 / 2 : ℝ) ^ (t + 1) * (1 / 2) ^ (D + 2)
            - 6 * (3 / 2 : ℝ) ^ (t + 1) - 1) / 8 * c := by
  have h32 : (3 / 2 : ℝ) ^ (t + 2) = (3 / 2) * (3 / 2) ^ (t + 1) := by
    rw [show t + 2 = (t + 1) + 1 by omega, pow_add]; ring
  have h12 : (1 / 2 : ℝ) ^ (D + 1) = 2 * (1 / 2) ^ (D + 2) := by
    rw [show D + 2 = (D + 1) + 1 by omega, pow_add]; ring
  rw [betaCDEA_eq, betaEACD_eq]
  simp only [betaA_closed, betaE_closed, betaD_closed, betaC_closed]
  rw [h32, h12]
  ring

/-- Value of the DEAC (s' = 0) difference at c = L. -/
theorem deac0_at_L (U Y : ℝ) (hden : (0 : ℝ) < 18 * U - 17) :
    (28 * Y - 9) / 4
        + (18 * U - 18 * U * Y + 36 * Y - 17) / 8
          * (18 / (18 * U - 17))
      = 19 * Y * (9 * U - 4) / (2 * (18 * U - 17)) := by
  field_simp [hden.ne']
  ring

/-- Value of the DEAC (s' = 1) difference at c = L. -/
theorem deac1_at_L (U Y : ℝ) (hden : (0 : ℝ) < 18 * U - 17) :
    (14 * Y - 9) / 4
        + (18 * U - 18 * U * Y + 22 * Y - 17) / 8
          * (18 / (18 * U - 17))
      = 5 * Y * (9 * U - 4) / (2 * (18 * U - 17)) := by
  field_simp [hden.ne']
  ring

/-- Value of the ACDE / EACD (s' = 0) difference at c = 2 / U. -/
theorem acde0_at_upper (U Y : ℝ) (hU : U ≠ 0) :
    9 * (7 * U * Y - 1) / 4
        + (63 * U * Y - 18 * U - 1) / 8 * (2 / U)
      = (63 * U ^ 2 * Y + 63 * U * Y - 27 * U - 1) / (4 * U) := by
  field_simp [hU]
  ring

/-- Value of the ACDE (s' = 1) difference at c = 2 / U. -/
theorem acde1_at_upper (U Y : ℝ) (hU : U ≠ 0) :
    (27 * U * Y - 5) / 4
        + 3 * (9 * U * Y - 6 * U + 1) / 8 * (2 / U)
      = (27 * U ^ 2 * Y + 27 * U * Y - 23 * U + 3) / (4 * U) := by
  field_simp [hU]
  ring

/-- Value of the EACD (s' = 1) difference at c = 2 / U. -/
theorem eacd1_at_upper (U Y : ℝ) (hU : U ≠ 0) :
    3 * (7 * U * Y - 3) / 4
        + (15 * U * Y - 6 * U - 1) / 8 * (2 / U)
      = (21 * U ^ 2 * Y + 15 * U * Y - 15 * U - 1) / (4 * U) := by
  field_simp [hU]
  ring

/-- Sharpness against all s' partners: for every D ≥ 3, with
t the index giving zstar in (2, 3] and
L = 18 / (18 * (3/2)^(1+t) - 17), we have L < thr_D, and for
every c in (L, thr_D) the extremal CDEA block (counts
g = D + 2, d = t + 1, e = 2, a = 1) strictly beats all twelve
partners ACDE / DEAC / EACD at s' = 0, 1, 2 and 3, where the
partner counts at s' are g = D + s', d = t + 3 - s', e = s',
a = 3 - s'. -/
theorem exists_sharp_window_all_sprime (D : ℕ) (hD : 3 ≤ D) :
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
          betaACDE D (t + 3) 0 3 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaDEAC D (t + 3) 0 3 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaEACD D (t + 3) 0 3 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaACDE (D + 1) (t + 2) 1 2 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaDEAC (D + 1) (t + 2) 1 2 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaEACD (D + 1) (t + 2) 1 2 c
              < betaCDEA (D + 2) (t + 1) 2 1 c
            ∧ betaACDE (D + 2) (t + 1) 2 1 c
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
  obtain ⟨t, hz2, hz3, hLthr, hwin⟩ := exists_sharp_window_all D hD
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
  obtain ⟨hacde2, hdeac2, heacd2, hacde3, hdeac3, heacd3⟩ :=
    hwin c hcL hcthr
  have hcM' : c < (5 / 2) / ((9 / 4) * U - 9 / 4) := by
    have h := lt_of_lt_of_le hcthr (min_le_right _ _)
    rwa [hcM] at h
  have hden : (0 : ℝ) < 18 * U - 17 := by linarith
  have hcL' : 18 / (18 * U - 17) < c := hcL
  have hcpos : (0 : ℝ) < c :=
    lt_trans (by positivity) hcL'
  have hcupper : c < 2 / U := by
    rw [lt_div_iff₀ hUpos]
    have hden2 : (0 : ℝ) < (9 / 4) * U - 9 / 4 := by linarith
    have h := (lt_div_iff₀ hden2).mp hcM'
    nlinarith [mul_pos hcpos (show (0 : ℝ) < U - 28 by linarith)]
  have hUUY : U * (8 / 9 : ℝ) < U * (U * Y) :=
    mul_lt_mul_of_pos_left hUYgt hUpos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hacde2, hdeac2, heacd2,
    hacde3, hdeac3, heacd3⟩
  · -- ACDE at s' = 0, negative slope
    have hdiff := extremal_sub_acde0 D t c
    rw [hUpow, ← hYdef] at hdiff
    have hpos : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
        - betaACDE D (t + 3) 0 3 c := by
      rw [hdiff]
      apply pos_of_lt_upper _ hcupper
      · rw [acde0_at_upper U Y hUpos.ne']
        apply div_pos _ (by linarith)
        nlinarith [hUUY, hUYgt, hUbig]
      · linarith
    linarith
  · -- DEAC at s' = 0, positive slope
    have hdiff := extremal_sub_deac0 D t c
    rw [hUpow, ← hYdef] at hdiff
    have hpos : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
        - betaDEAC D (t + 3) 0 3 c := by
      rw [hdiff]
      have h := pos_of_gt_L (a := (28 * Y - 9) / 4)
        (b := (18 * U - 18 * U * Y + 36 * Y - 17) / 8)
        (L := 18 / (18 * U - 17)) (by nlinarith [hUYle, hYpos])
        hcL' ?_
      · exact h
      · rw [deac0_at_L U Y hden]
        exact div_pos (by nlinarith [hYpos, hUbig]) (by linarith)
    linarith
  · -- EACD at s' = 0, negative slope
    have hdiff := extremal_sub_eacd0 D t c
    rw [hUpow, ← hYdef] at hdiff
    have hpos : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
        - betaEACD D (t + 3) 0 3 c := by
      rw [hdiff]
      apply pos_of_lt_upper _ hcupper
      · rw [acde0_at_upper U Y hUpos.ne']
        apply div_pos _ (by linarith)
        nlinarith [hUUY, hUYgt, hUbig]
      · linarith
    linarith
  · -- ACDE at s' = 1, negative slope
    have hdiff := extremal_sub_acde1 D t c
    rw [hUpow, ← hYdef] at hdiff
    have hpos : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
        - betaACDE (D + 1) (t + 2) 1 2 c := by
      rw [hdiff]
      apply pos_of_lt_upper _ hcupper
      · rw [acde1_at_upper U Y hUpos.ne']
        apply div_pos _ (by linarith)
        nlinarith [hUUY, hUYgt, hUbig]
      · linarith
    linarith
  · -- DEAC at s' = 1, positive slope
    have hdiff := extremal_sub_deac1 D t c
    rw [hUpow, ← hYdef] at hdiff
    have hpos : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
        - betaDEAC (D + 1) (t + 2) 1 2 c := by
      rw [hdiff]
      have h := pos_of_gt_L (a := (14 * Y - 9) / 4)
        (b := (18 * U - 18 * U * Y + 22 * Y - 17) / 8)
        (L := 18 / (18 * U - 17)) (by nlinarith [hUYle, hYpos])
        hcL' ?_
      · exact h
      · rw [deac1_at_L U Y hden]
        exact div_pos (by nlinarith [hYpos, hUbig]) (by linarith)
    linarith
  · -- EACD at s' = 1, negative slope
    have hdiff := extremal_sub_eacd1 D t c
    rw [hUpow, ← hYdef] at hdiff
    have hpos : 0 < betaCDEA (D + 2) (t + 1) 2 1 c
        - betaEACD (D + 1) (t + 2) 1 2 c := by
      rw [hdiff]
      apply pos_of_lt_upper _ hcupper
      · rw [eacd1_at_upper U Y hUpos.ne']
        apply div_pos _ (by linarith)
        nlinarith [hUUY, hUYgt, hUbig]
      · linarith
    linarith

#print axioms pos_of_lt_upper
#print axioms extremal_sub_acde0
#print axioms extremal_sub_eacd0
#print axioms extremal_sub_deac0
#print axioms extremal_sub_acde1
#print axioms extremal_sub_deac1
#print axioms extremal_sub_eacd1
#print axioms deac0_at_L
#print axioms deac1_at_L
#print axioms acde0_at_upper
#print axioms acde1_at_upper
#print axioms eacd1_at_upper
#print axioms exists_sharp_window_all_sprime
end CollatzConjecture.ThrDExtremalityStage89
