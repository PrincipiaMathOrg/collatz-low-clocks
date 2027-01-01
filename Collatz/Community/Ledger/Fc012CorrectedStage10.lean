import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage9

/-! Fc012CorrectedStage10 for lean-b5a0e173fb47: EACD witness bound
gap >= 5/8 - 4/V at delta=2, t=2s, c0=1/V^2, s>=16, i<=s+2, from
stage9 identity. Cases i=s+2 (P=0, A-term>=-2/V), i=s+1, i=s,
i<=s-1 (P>=A-term via (1-Xi)U>=(9/2)(2-Yi)2^i). Small terms
(1/4+W)/V^2<=1/V, 1/V^3>=0, 2W-2W/(3/2)^i>=-2W/(3/2)^i handled
inside case bounds. E sandwich/Gamma NOT established. -/
namespace Fc012CorrectedStage10

open Fc012CorrectedStage1 Fc012CorrectedStage9

theorem gap_eacd_at_c0_ge {s i : ℕ} (hs : 16 ≤ s) (hi : i ≤ s + 2) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s
      ≤ gap s 2 (2 * s) i 2 (1 / ((3 / 2 : ℝ) ^ s) ^ 2) := by
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  set U : ℝ := (3 / 2 : ℝ) ^ (2 * s + 2) with hUdef
  set W : ℝ := U / 2 ^ (s + 4) with hWdef
  have hV : (0 : ℝ) < V := by positivity
  have hV1 : (1 : ℝ) ≤ V := by
    rw [hVdef]; exact one_le_pow₀ (by norm_num)
  have hU : U = 9 / 4 * V ^ 2 := by
    rw [hUdef, hVdef, pow_add, show 2 * s = s * 2 from by ring, pow_mul]
    norm_num; ring
  have h98 : (6 : ℝ) ≤ (9 / 8 : ℝ) ^ s := by
    calc (6 : ℝ) ≤ (9 / 8 : ℝ) ^ 16 := by norm_num
      _ ≤ (9 / 8 : ℝ) ^ s :=
          pow_le_pow_right₀ (by norm_num) hs
  rw [gap_eacd_at_c0_eq]
  simp only [← hVdef, ← hUdef]
  -- small term bound
  have hsmall : (1 / 4 + U / 2 ^ (s + 4)) / V ^ 2 ≤ 1 / V := by
    have hW : U / 2 ^ (s + 4) / V ^ 2 = 9 / (4 * 2 ^ (s + 4)) := by
      rw [hU]; field_simp [ne_of_gt hV]
    have h1 : (1 : ℝ) / 4 / V ^ 2 ≤ 1 / (2 * V) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hV, hV1]
    have h2 : U / 2 ^ (s + 4) / V ^ 2 ≤ 1 / (2 * V) := by
      rw [hW, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : V ≤ 2 ^ s := by
        rw [hVdef]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) s
      have h4 : (2 : ℝ) ^ (s + 4) = 16 * 2 ^ s := by
        rw [pow_add]; norm_num; ring
      rw [h4]
      nlinarith [h3, pow_pos (by norm_num : (0 : ℝ) < 2) s]
    have heq : (1 / 4 + U / 2 ^ (s + 4)) / V ^ 2
        = 1 / 4 / V ^ 2 + U / 2 ^ (s + 4) / V ^ 2 := by ring
    rw [heq]
    have : (1 : ℝ) / (2 * V) + 1 / (2 * V) = 1 / V := by
      field_simp [ne_of_gt hV]; ring
    linarith
  have hpos3 : (0 : ℝ) ≤ 1 / V ^ 3 := by positivity
  -- main case bound: P + 2W - 2W/(3/2)^i - Aterm >= -2/V
  have hmain : -2 / V ≤
      (1 - 1 / 2 ^ (s + 2 - i)) * U / (2 * 3 ^ i)
        + (2 * (U / 2 ^ (s + 4))
            - 2 * (U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ i)
        - (9 / 4) * (2 - 1 / 2 ^ (i + 2)) / (3 / 2 : ℝ) ^ i := by
    have hWpos : (0 : ℝ) ≤ U / 2 ^ (s + 4) := by positivity
    have hPpos : (0 : ℝ) ≤
        (1 - 1 / 2 ^ (s + 2 - i)) * U / (2 * 3 ^ i) := by
      apply div_nonneg _ (by positivity)
      apply mul_nonneg _ (by positivity)
      have : (1 : ℝ) / 2 ^ (s + 2 - i) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      linarith
    by_cases hi2 : i = s + 2
    · subst hi2
      have hP : (1 - 1 / 2 ^ (s + 2 - (s + 2)) : ℝ) = 0 := by norm_num
      rw [hP]
      simp only [zero_mul, zero_div, add_zero]
      have hA : (9 / 4) * (2 - 1 / 2 ^ (s + 2 + 2)) / (3 / 2 : ℝ) ^ (s + 2)
          ≤ 2 / V := by
        have hden : (3 / 2 : ℝ) ^ (s + 2) = 9 / 4 * V := by
          rw [hVdef, pow_add]; norm_num; ring
        rw [hden, div_le_div_iff₀ (by positivity) hV]
        have : (1 : ℝ) / 2 ^ (s + 2 + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact one_le_pow₀ (by norm_num)
        have hx0 : (0 : ℝ) ≤ 1 / 2 ^ (s + 2 + 2) := by positivity
        nlinarith [hV, this, hx0, mul_nonneg hx0 (le_of_lt hV)]
      have hW2 : (0 : ℝ) ≤ 2 * (U / 2 ^ (s + 4))
          - 2 * (U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ (s + 2) := by
        have hden : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (s + 2) :=
          one_le_pow₀ (by norm_num)
        have hle := div_le_self hWpos hden
        have heq2 : 2 * (U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ (s + 2)
            = 2 * ((U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ (s + 2)) := by ring
        rw [heq2]; linarith only [hle]
      have hsum := add_le_add hW2 (neg_le_neg hA)
      convert hsum using 1 <;> ring
    · -- i <= s+1: P >= 2W/(3/2)^i and P >= Aterm - 2/V + 2W/(3/2)^i - 2W
      -- combined via P*(3/2)^i bound split i=s+1 / i<=s
      have hi1 : i ≤ s + 1 := by omega
      have hXi : (1 : ℝ) / 2 ^ (s + 2 - i) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ^ 1 ≤ 2 ^ (s + 2 - i) := by
          apply pow_le_pow_right₀ (by norm_num); omega
        simpa using this
      -- key: (1-Xi)U >= (9/2)(2-Yi)2^i - 2*(3/2)^i/V*2^i ... use
      -- P >= Aterm - 2/V suffices with 2W-2W/(3/2)^i >= -2W/(3/2)^i
      -- and P >= 2W/(3/2)^i separately is false jointly; instead
      -- prove P + 2W >= Aterm + 2W/(3/2)^i - 2/V directly by
      -- cross-multiplication in the two subcases.
      by_cases hi1' : i = s + 1
      · subst hi1'
        have hXi' : (1 : ℝ) / 2 ^ (s + 2 - (s + 1)) = 1 / 2 := by
          norm_num
        rw [hXi']
        have hPval : (1 - 1 / 2 : ℝ) * U / (2 * 3 ^ (s + 1))
            = 3 / 16 * (3 / 4 : ℝ) ^ s := by
          rw [hU, hVdef]
          rw [show (3 : ℝ) ^ (s + 1) = 3 * 3 ^ s from by rw [pow_succ]; ring]
          field_simp
          have hVs : ((3 / 2 : ℝ) ^ s) ^ 2 = (9 / 4 : ℝ) ^ s := by
            rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
          rw [hVs]
          have heq9 : (3 : ℝ) ^ s * (3 / 4) ^ s = (9 / 4) ^ s := by
            rw [← mul_pow]; norm_num
          rw [show (2 : ℝ) ^ 2 * 4 * 3 ^ 2 * 3 ^ s * (3 / 4) ^ s
              = 144 * (3 ^ s * (3 / 4) ^ s) by ring, heq9]
          ring
        have hA : (9 / 4) * (2 - 1 / 2 ^ (s + 1 + 2)) / (3 / 2 : ℝ) ^ (s + 1)
            ≤ 3 / V := by
          have hden : (3 / 2 : ℝ) ^ (s + 1) = 3 / 2 * V := by
            rw [hVdef, pow_succ]; ring
          rw [hden, div_le_div_iff₀ (by positivity) hV]
          have : (1 : ℝ) / 2 ^ (s + 1 + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact one_le_pow₀ (by norm_num)
          have hx0 : (0 : ℝ) ≤ 1 / 2 ^ (s + 1 + 2) := by positivity
          nlinarith [hV, this, hx0]
        have hW2 : (0 : ℝ) ≤ 2 * (U / 2 ^ (s + 4))
            - 2 * (U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ (s + 1) := by
          have hden : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (s + 1) :=
            one_le_pow₀ (by norm_num)
          have hle := div_le_self hWpos hden
          have heq2 : 2 * (U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ (s + 1)
              = 2 * ((U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ (s + 1)) := by ring
          rw [heq2]; linarith only [hle]
        have hPV : 1 / V ≤ (1 - 1 / 2 : ℝ) * U / (2 * 3 ^ (s + 1)) := by
          rw [hPval, hVdef, div_le_iff₀ (by positivity)]
          have heq : (3 / 16) * (3 / 4 : ℝ) ^ s * (3 / 2 : ℝ) ^ s
              = 3 / 16 * (9 / 8 : ℝ) ^ s := by
            rw [mul_assoc, ← mul_pow]; norm_num
          rw [heq]
          nlinarith [h98]
        have hsum := add_le_add (add_le_add hPV hW2) (neg_le_neg hA)
        convert hsum using 1 <;> ring
      · have hi0 : i ≤ s := by omega
        -- P >= Aterm and 2W-2W/(3/2)^i >= 0
        have hW2 : (0 : ℝ) ≤ 2 * (U / 2 ^ (s + 4))
            - 2 * (U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ i := by
          have hden : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ i :=
            one_le_pow₀ (by norm_num)
          have hle := div_le_self hWpos hden
          have heq2 : 2 * (U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ i
              = 2 * ((U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ i) := by ring
          rw [heq2]; linarith only [hle]
        have hPA : (9 / 4) * (2 - 1 / 2 ^ (i + 2)) / (3 / 2 : ℝ) ^ i
            ≤ (1 - 1 / 2 ^ (s + 2 - i)) * U / (2 * 3 ^ i) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 : (3 : ℝ) ^ i = 2 ^ i * (3 / 2 : ℝ) ^ i := by
            rw [← mul_pow]; norm_num
          have hkey : (9 / 2) * (2 - 1 / 2 ^ (i + 2)) * 2 ^ i
              ≤ (1 - 1 / 2 ^ (s + 2 - i)) * U := by
            have hYi : (1 : ℝ) / 2 ^ (i + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]
              exact one_le_pow₀ (by norm_num)
            have h2i : (2 : ℝ) ^ i ≤ 2 ^ s :=
              pow_le_pow_right₀ (by norm_num) hi0
            rw [hU, hVdef]
            have hVs : ((3 / 2 : ℝ) ^ s) ^ 2 = (9 / 4 : ℝ) ^ s := by
              rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
            rw [hVs]
            have h98' : (9 / 4 : ℝ) ^ s = 2 ^ s * (9 / 8 : ℝ) ^ s := by
              rw [← mul_pow]; norm_num
            rw [h98']
            have hXi4 : (1 : ℝ) / 2 ^ (s + 2 - i) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have hpow : (2 : ℝ) ^ 2 ≤ 2 ^ (s + 2 - i) := by
                apply pow_le_pow_right₀ (by norm_num); omega
              nlinarith [hpow]
            have hprod : (9 / 2 : ℝ) * (2 - 1 / 2 ^ (i + 2)) * 2 ^ i
                ≤ 9 * 2 ^ s := by
              have hYi0 : (0 : ℝ) ≤ 1 / 2 ^ (i + 2) := by positivity
              have hmul := mul_le_mul
                (show (9 / 2 : ℝ) * (2 - 1 / 2 ^ (i + 2)) ≤ 9 by
                  nlinarith only [hYi0])
                h2i (by positivity) (by norm_num)
              exact hmul
            have h2s : (0 : ℝ) < 2 ^ s := by positivity
            have hR : (9 : ℝ) * 2 ^ s
                ≤ (1 - 1 / 2 ^ (s + 2 - i)) * (9 / 4 * (2 ^ s * (9 / 8 : ℝ) ^ s)) := by
              have hmul := mul_le_mul (show (3 / 4 : ℝ) ≤ 1 - 1 / 2 ^ (s + 2 - i) by linarith only [hXi4])
                (show (9 / 4 : ℝ) * (2 ^ s * 6) ≤ 9 / 4 * (2 ^ s * (9 / 8 : ℝ) ^ s) by
                  have := mul_le_mul_of_nonneg_left h98 (le_of_lt h2s)
                  nlinarith only [this, h2s])
                (by positivity) (by linarith only [hXi4])
              nlinarith only [hmul, h2s]
            linarith only [hprod, hR]
          have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ i := by positivity
          have hmul := mul_le_mul_of_nonneg_right hkey (le_of_lt hpos)
          have heq1 : (9 / 2) * (2 - 1 / 2 ^ (i + 2)) * 2 ^ i * (3 / 2 : ℝ) ^ i
              = (9 / 4) * (2 - 1 / 2 ^ (i + 2)) * (2 * 3 ^ i) := by
            rw [h3]; ring
          rw [heq1] at hmul
          linarith only [hmul]
        have h2V : (0 : ℝ) ≤ 2 / V := by positivity
        have hAW : (0 : ℝ) ≤ (1 - 1 / 2 ^ (s + 2 - i)) * U / (2 * 3 ^ i)
            + (2 * (U / 2 ^ (s + 4))
                - 2 * (U / 2 ^ (s + 4)) / (3 / 2 : ℝ) ^ i)
            - (9 / 4) * (2 - 1 / 2 ^ (i + 2)) / (3 / 2 : ℝ) ^ i := by
          have h := sub_le_sub_right (add_le_add hPA hW2)
            ((9 / 4) * (2 - 1 / 2 ^ (i + 2)) / (3 / 2 : ℝ) ^ i)
          simpa using h
        have hneg : (-2 : ℝ) / V ≤ 0 := by
          rw [show (-2 : ℝ) / V = -(2 / V) from by ring]
          exact neg_nonpos.mpr h2V
        exact le_trans hneg hAW
  -- assemble from identity
  have hV3 : ((3 / 2 : ℝ) ^ s) = V := rfl
  have hsum := add_le_add (add_le_add (add_le_add hmain (neg_le_neg hsmall)) hpos3)
    (le_refl (5 / 8 - 1 / V : ℝ))
  convert hsum using 1 <;> ring

end Fc012CorrectedStage10
