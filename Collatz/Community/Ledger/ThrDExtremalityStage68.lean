import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage67

/-! Stage 68 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): wire the exceptional case (s,a) = (2,1) into the
sandwich conclusion.  The stage 58-65 hcase branches (iii)/(iv)
have the s = 3 form and do not apply to s = 2; instead we feed
dispatch2's left branch directly: with zp = ((3/2)^2 (3/2)^d)
(1/2)^(2+delta) > 2, delta = D >= 3, the roots are
c_A = AN(zp)/2^D and c_M = MN(zp)/2^D (stage 67 forms), while the
threshold branches at zstar are AN(zstar)/2^D and MN(zstar)/2^D.
Stage 67 min_s2_mono then gives min(c_A,c_M) <= thr(zstar)
whenever 2 < zstar <= zp, and AN <= 1/4 + 1/(16 zp) + 17/1760
< 80/247 gives c_A < c under (80/247)/2^D <= c.  Remaining:
discharging zstar <= zp from the lattice zp = (3/2)^k zstar,
weakening c to thr <= c inside the core stages, and extremality
in part-goal parameters, which is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage68

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityMax
open CollatzConjecture.ThrDExtremalityStage65
open CollatzConjecture.ThrDExtremalityStage67

theorem an_div (z : ℝ) (D : ℕ) (hz : 2 < z) :
    ((2 * z + 1 / 2) / (8 * z - (1 / 2) ^ D * (z + 9 / 4))) / 2 ^ D
      = (2 * z + 1 / 2) / (2 * (z * 2 ^ (D + 2)) - z - 9 / 4) := by
  set q : ℝ := 2 ^ D with hqdef
  have hq : (0 : ℝ) < q := by rw [hqdef]; positivity
  have hq1 : (1 : ℝ) ≤ q := by
    rw [hqdef]
    calc (1 : ℝ) = 2 ^ 0 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) (Nat.zero_le D)
  have he : (1 / 2 : ℝ) ^ D = 1 / q := by
    rw [hqdef, div_pow, one_pow]
  have hpow2 : (2 : ℝ) ^ (D + 2) = 4 * q := by
    rw [hqdef, pow_add]; ring
  have hden1 : (0 : ℝ) < 8 * z - (1 / q) * (z + 9 / 4) := by
    have hinv : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    rw [one_div, sub_pos]
    nlinarith [hz,
      mul_le_mul_of_nonneg_right hinv (by linarith : (0:ℝ) ≤ z + 9 / 4)]
  have hden2 : (0 : ℝ) < 2 * (z * (4 * q)) - z - 9 / 4 := by
    nlinarith [hz, hq1,
      mul_le_mul_of_nonneg_left hq1 (by linarith : (0:ℝ) ≤ 8 * z)]
  rw [he, hpow2]
  field_simp [ne_of_gt hden1, ne_of_gt hden2, ne_of_gt hq]
  ring

theorem mn_div (z : ℝ) (D : ℕ) (hz : 2 < z) :
    ((5 / 2 : ℝ) / (4 * z - 9 * (1 / 2) ^ D / 4)) / 2 ^ D
      = (5 / 2) / (z * 2 ^ (D + 2) - 9 / 4) := by
  set q : ℝ := 2 ^ D with hqdef
  have hq : (0 : ℝ) < q := by rw [hqdef]; positivity
  have hq1 : (1 : ℝ) ≤ q := by
    rw [hqdef]
    calc (1 : ℝ) = 2 ^ 0 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) (Nat.zero_le D)
  have he : (1 / 2 : ℝ) ^ D = 1 / q := by
    rw [hqdef, div_pow, one_pow]
  have hpow2 : (2 : ℝ) ^ (D + 2) = 4 * q := by
    rw [hqdef, pow_add]; ring
  have hden1 : (0 : ℝ) < 4 * z - 9 * (1 / q) / 4 := by
    have hinv : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    rw [one_div, sub_pos]
    nlinarith [hz, hinv]
  have hden2 : (0 : ℝ) < z * (4 * q) - 9 / 4 := by
    nlinarith [hz, hq1,
      mul_le_mul_of_nonneg_left hq1 (by linarith : (0:ℝ) ≤ 4 * z)]
  rw [he, hpow2]
  field_simp [ne_of_gt hden1, ne_of_gt hden2, ne_of_gt hq]

theorem ca_s2_eq (delta d D : ℕ) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) < ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)) :
    ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
          + 2 * (3 / 2) ^ 2 - 4)
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
          - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta) - (3 / 2) ^ 2))
      = ((2 * (((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)) + 1 / 2)
          / (8 * (((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta))
            - (1 / 2) ^ D
              * ((((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta))
                + 9 / 4))) / 2 ^ D := by
  have h := an_s2_eq delta d D hD hdelta hzp
  have heq : (1 / 2 : ℝ) ^ delta = (1 / 2) ^ D := by rw [hdelta]
  rw [heq] at h
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ D ≠ 0)]
  rw [mul_comm]
  exact h

theorem cm_s2_eq (delta d D : ℕ) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) < ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)) :
    ((2 * (3 / 2 : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
          - 4 * (1 - (1 / 2) ^ 1))
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d) * (1 - (1 / 2) ^ 1)
          - (3 / 2) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)))
      = ((5 / 2 : ℝ) / (4 * (((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d)
            * (1 / 2) ^ (2 + delta))
          - 9 * (1 / 2) ^ D / 4)) / 2 ^ D := by
  subst hdelta
  set W : ℝ := (3 / 2) ^ 2 * (3 / 2) ^ d with hWdef
  set zp : ℝ := W * (1 / 2) ^ (2 + delta) with hzpdef
  have hz : (2 : ℝ) < zp := hzp
  have hWzp : W = zp * 2 ^ (delta + 2) := by
    have h : (1 / 2 : ℝ) ^ (2 + delta) * 2 ^ (delta + 2) = 1 := by
      have hpow : (1 / 2 : ℝ) ^ delta * (2 : ℝ) ^ delta = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ (2 + delta) * 2 ^ (delta + 2)
          = ((1 / 2) ^ 2 * 2 ^ 2)
            * ((1 / 2) ^ delta * (2 : ℝ) ^ delta) := by
            rw [pow_add, pow_add]; ring
        _ = 1 := by rw [hpow]; norm_num
    calc W = W * ((1 / 2) ^ (2 + delta) * 2 ^ (delta + 2)) := by
          rw [h]; ring
      _ = zp * 2 ^ (delta + 2) := by rw [hzpdef]; ring
  have hnum : 2 * (3 / 2 : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
      - 4 * (1 - (1 / 2) ^ 1) = 5 / 2 := by norm_num
  have hden : 2 * W * (1 - (1 / 2 : ℝ) ^ 1)
      - (3 / 2) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
      = zp * 2 ^ (delta + 2) - 9 / 4 := by
    rw [← hWzp]; ring
  rw [hnum, hden, ← mn_div zp delta hz]

theorem div_mono_right_aux {x y q : ℝ} (hq : 0 < q) (h : x ≤ y) :
    x / q ≤ y / q := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hq.le)

theorem min_div_mono_aux {a b c d q : ℝ} (hq : 0 < q)
    (h : min a b ≤ min c d) :
    min (a / q) (b / q) ≤ min (c / q) (d / q) := by
  have h1 : min (a / q) (b / q) ≤ (min a b) / q := by
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]; exact min_le_left _ _
    · rw [min_eq_right hab]; exact min_le_right _ _
  have h2 : (min c d) / q ≤ min (c / q) (d / q) := by
    apply le_min
    · exact div_mono_right_aux hq (min_le_left c d)
    · exact div_mono_right_aux hq (min_le_right c d)
  exact le_trans h1 (le_trans (div_mono_right_aux hq h) h2)

theorem min_s2_le_thr (delta d D : ℕ) (zstar Wstar : ℝ)
    (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) < ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar)
    (hzle : zstar ≤ ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)) :
    min ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
          + 2 * (3 / 2) ^ 2 - 4)
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
          - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta) - (3 / 2) ^ 2))
        ((2 * (3 / 2 : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
            - 4 * (1 - (1 / 2) ^ 1))
          / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d) * (1 - (1 / 2) ^ 1)
            - (3 / 2) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)))
      ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) := by
  have he : (1 / 2 : ℝ) ^ D ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ D ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
      _ = 1 / 8 := by norm_num
  have hmono := min_s2_mono zstar
    (((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta))
    ((1 / 2) ^ D) hzstar hzle (by positivity) he
  rw [ca_s2_eq delta d D hD hdelta hzp, cm_s2_eq delta d D hD hdelta hzp,
    hWs, ← an_div zstar D hzstar, ← mn_div zstar D hzstar]
  exact min_div_mono_aux (by positivity : (0 : ℝ) < 2 ^ D) hmono

theorem cdea_le_max_sandwich_counts_stage68_s2 (delta d : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : 1 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) < ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hzle : zstar ≤ ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta))
    (hc : (80 / 247) / 2 ^ D ≤ c) :
    betaA 1 (betaE 2 (betaD d c (betaC (2 + delta) c 0)))
      ≤ max (betaE 2 (betaD d c (betaC (2 + delta) c (betaA 1 0))))
          (max (betaC (2 + delta) c (betaA 1 (betaE 2 (betaD d c 0))))
            (betaE (2 + 1) (betaD (d - 1) c
              (betaC (2 + delta + 1) c (betaA 0 0)))))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
          + 2 * (3 / 2) ^ 2 - 4)
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
          - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta) - (3 / 2) ^ 2))
          ((2 * (3 / 2 : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
            - 4 * (1 - (1 / 2) ^ 1))
          / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d) * (1 - (1 / 2) ^ 1)
            - (3 / 2) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1))) < c
      ∧ ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
          + 2 * (3 / 2) ^ 2 - 4)
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
          - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta) - (3 / 2) ^ 2)) < c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D := by
  set W : ℝ := (3 / 2) ^ 2 * (3 / 2) ^ d with hWdef
  set zp : ℝ := W * (1 / 2) ^ (2 + delta) with hzpdef
  have hqpos : (0 : ℝ) < 2 ^ D := by positivity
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
  have hthr := thr_bounds D zstar Wstar hD hWs hzstar hzstar3
  have hthrc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
        ((5 / 2) / (Wstar - 9 / 4)) ≤ c :=
    le_trans hthr.2 (le_trans
      (div_mono_right_aux hqpos (by norm_num : (16 / 55 : ℝ) ≤ 80 / 247)) hc)
  have hbeta := cdea_le_max_of_dispatch2 (2 + delta) d 2 1 c
    (min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
      ((5 / 2) / (Wstar - 9 / 4)))
    had (by norm_num)
    (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    hdenA hdenM hdenL hthrc
    (Or.inl (min_s2_le_thr delta d D zstar Wstar hD hdelta hzp hWs
      hzstar hzle))
  have han := an_s2_bound delta d D hD hdelta hzp
  have hzp2 : (2 : ℝ) < zp := hzp
  have hfrac : 1 / (16 * zp) < 1 / 32 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hcAlt : ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
          + 2 * (3 / 2) ^ 2 - 4)
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
          - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta)
          - (3 / 2) ^ 2)) < c := by
    have hlt : (2 : ℝ) ^ D * ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d
            * (1 / 2) ^ (2 + delta)) + 2 * (3 / 2) ^ 2 - 4)
          / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
            - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta)
            - (3 / 2) ^ 2)) < 80 / 247 := by
      have hfrac' : 1 / (16 * (((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d)
            * (1 / 2) ^ (2 + delta))) < 1 / 32 :=
        one_div_lt_one_div_of_lt (by norm_num) (by
          rw [show ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)
            = zp from rfl]
          linarith [hzp])
      linarith [han, hfrac']
    have hlt2 : ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
          + 2 * (3 / 2) ^ 2 - 4)
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
          - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta)
          - (3 / 2) ^ 2)) < (80 / 247) / 2 ^ D := by
      rw [lt_div_iff₀ hqpos, mul_comm]
      exact hlt
    exact lt_of_lt_of_le hlt2 hc
  exact ⟨hbeta, lt_of_le_of_lt (min_le_left _ _) hcAlt, hcAlt,
    hthr.1, hthrc, hthr.2⟩

#print axioms an_div
#print axioms mn_div
#print axioms ca_s2_eq
#print axioms cm_s2_eq
#print axioms min_s2_le_thr
#print axioms cdea_le_max_sandwich_counts_stage68_s2
end CollatzConjecture.ThrDExtremalityStage68
