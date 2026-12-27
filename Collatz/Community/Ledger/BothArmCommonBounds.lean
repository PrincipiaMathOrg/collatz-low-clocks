import Mathlib
import Collatz.Community.Ledger.BothArmCore
import Collatz.Community.Ledger.BothArmSlopeApplication

namespace CollatzConjecture.BothArmSlopeApplication

set_option maxHeartbeats 400000 in
/-- Common factor bounds for both pairings. -/
theorem common_bounds {M j p op ou ol mu ml B Bp Zj c W u au al ap yu yl : ℕ}
    (hM : 10 ≤ M) (hW : W = 2 ^ (4 * M + 100)) (hu : 1 ≤ u) (hc : 1 ≤ c)
    (hB : 27 * B + 2 = 16 * W * u)
    (hZj : (Zj : ℚ) + 1 = (3 / 2) ^ j * 6 * W * u)
    (hBp : 2 ^ p * Bp = 3 ^ op * B + ap)
    (hap : 2 ^ op * ap < 2 ^ p * 3 ^ op)
    (hupper : 2 ^ mu * Zj = 3 ^ ou * yu + au)
    (hau : 2 ^ ou * au < 2 ^ mu * 3 ^ ou)
    (hlower : 2 ^ ml * Bp = 3 ^ ol * yl + al)
    (hal : 2 ^ ol * al < 2 ^ ml * 3 ^ ol)
    (hyu : 0 < yu) (hyl : 0 < yl)
    (hou_cap : ou ≤ j + M + 6) (hol_cap : ol ≤ op + M + 4)
    (hop : op ≤ 40) (hevens : p - op ≤ 41) (hop_p : op ≤ p)
    (hcomp : B ≤ 1769481 * c) (hcB : c < B) :
    (au : ℚ) / (3 ^ ou * yu) ≤ etaS M
    ∧ (al : ℚ) / (3 ^ ol * yl) ≤ etaS M
    ∧ (ap : ℚ) / (3 ^ op * B) ≤ etaS M
    ∧ |((B : ℚ) / Zj) / ((8 / 81) * (2 / 3) ^ j) - 1| ≤ etaS M
    ∧ 1 / (9 * (c : ℚ)) ≤ etaS M
    ∧ 0 ≤ (au : ℚ) / (3 ^ ou * yu)
    ∧ 0 ≤ (al : ℚ) / (3 ^ ol * yl)
    ∧ 0 ≤ (ap : ℚ) / (3 ^ op * B)
    ∧ 1 / 2 ≤ ((B : ℚ) / Zj) / ((8 / 81) * (2 / 3) ^ j)
    ∧ |((B : ℚ) / Zj) / ((8 / 81) * (2 / 3) ^ j) - 1| ≤ 1 / (4 * W)
    ∧ 0 < B ∧ 0 < Bp ∧ 0 < Zj := by
  have hW1 : 1 ≤ W := by
    rw [hW]; exact Nat.one_le_two_pow
  have hBpos : 0 < B := by
    have h1 : 16 ≤ 16 * W * u := by
      have h2 : 0 < W * u := Nat.mul_pos hW1 hu
      nlinarith only [h2]
    omega
  have hBppos : 0 < Bp := by
    by_contra h
    interval_cases Bp
    simp at hBp
    have : 0 < 3 ^ op * B := Nat.mul_pos (by positivity) hBpos
    omega
  have h32j : (1 : ℚ) ≤ (3 / 2) ^ j := one_le_pow₀ (by norm_num)
  have hZjpos : 0 < Zj := by
    have h1 : (6 : ℚ) ≤ (Zj : ℚ) + 1 := by
      rw [hZj]
      have hWQ : (1 : ℚ) ≤ W := by exact_mod_cast hW1
      have huQ : (1 : ℚ) ≤ u := by exact_mod_cast hu
      have hWu : (1 : ℚ) ≤ W * u := by nlinarith only [hWQ, huQ]
      calc (6 : ℚ) = 1 * 6 * 1 := by norm_num
        _ ≤ (3 / 2) ^ j * 6 * (W * u) := by
            apply mul_le_mul _ hWu (by norm_num) (by positivity)
            nlinarith only [h32j]
        _ = (3 / 2) ^ j * 6 * W * u := by ring
    have h5 : (5 : ℚ) ≤ Zj := by linarith only [h1]
    have h0 : (0 : ℚ) < Zj := by linarith only [h5]
    exact_mod_cast h0
  -- Strong lower bound for `B`.
  have hBstrong : (31 / 27 : ℚ) * 2 ^ (4 * M + 99) ≤ B := by
    have hBQ : 27 * (B : ℚ) + 2 = 16 * W * u := by exact_mod_cast hB
    have hWQ : (W : ℚ) = 2 * 2 ^ (4 * M + 99) := by
      rw [hW]
      have e : 4 * M + 100 = (4 * M + 99) + 1 := by ring
      rw [e, pow_succ]
      push_cast
      ring
    have huQ : (1 : ℚ) ≤ u := by exact_mod_cast hu
    have hpow : (2 : ℚ) ≤ 2 ^ (4 * M + 99) := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (4 * M + 99) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [hBQ, hWQ, huQ, hpow,
      mul_nonneg (show (0 : ℚ) ≤ 2 ^ (4 * M + 99) by positivity)
        (show (0 : ℚ) ≤ (u : ℚ) - 1 by linarith only [huQ])]
  have hBbig : (2 : ℚ) ^ (4 * M + 99) < B := by
    nlinarith only [hBstrong, pow_pos (show (0 : ℚ) < 2 by norm_num) (4 * M + 99)]
  -- Lower bound for `Zj`.
  have hZjge : (3 / 2 : ℚ) ^ j * (6 * W - 1) ≤ Zj := by
    have hWQ : (1 : ℚ) ≤ W := by exact_mod_cast hW1
    have huQ : (1 : ℚ) ≤ u := by exact_mod_cast hu
    have h1 : (3 / 2 : ℚ) ^ j * (6 * W - 1)
        ≤ (3 / 2) ^ j * 6 * W * u - 1 := by
      have h2 : (1 : ℚ) ≤ (3 / 2) ^ j * (6 * W * (u - 1) + 1) := by
        calc (1 : ℚ) = 1 * 1 := by norm_num
        _ ≤ (3 / 2) ^ j * (6 * W * (u - 1) + 1) := by
            apply mul_le_mul h32j _ (by norm_num) (by positivity)
            nlinarith only [hWQ, huQ]
      nlinarith only [h2]
    linarith only [hZj, h1]
  -- Lower bound for `Bp`.
  have hBpge : (31 / 27 : ℚ) * 3 ^ op * 2 ^ (4 * M + 99) / 2 ^ p ≤ Bp := by
    have hBpQ : (2 : ℚ) ^ p * Bp = 3 ^ op * B + ap := by exact_mod_cast hBp
    have hap0 : (0 : ℚ) ≤ ap := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ p)]
    nlinarith only [hBpQ, hBstrong, hap0,
      mul_le_mul_of_nonneg_left hBstrong
        (show (0 : ℚ) ≤ 3 ^ op by positivity)]
  have hS := etaS_le M hM
  have hSpos := etaS_pos M
  -- Epsilon upper.
  have heps_u : (au : ℚ) / (3 ^ ou * yu) ≤ etaS M := by
    have hru_lt : (3 / 2 : ℚ) ^ ou < Zj := by
      have h1 : (3 / 2 : ℚ) ^ ou ≤ (3 / 2) ^ j * (3 / 2) ^ (M + 6) := by
        have e : j + (M + 6) = ou + (j + M + 6 - ou) := by omega
        have h2 : (3 / 2 : ℚ) ^ (j + (M + 6)) = (3 / 2) ^ j * (3 / 2) ^ (M + 6) :=
          pow_add _ _ _
        have h3 : (3 / 2 : ℚ) ^ ou ≤ (3 / 2) ^ (j + (M + 6)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [h2, h3]
      have h2 : (3 / 2 : ℚ) ^ (M + 6) < 6 * W - 1 := by
        have h3 : (3 / 2 : ℚ) ^ (M + 6) ≤ 2 ^ (M + 6) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have h4 : (2 : ℚ) ^ (M + 6) ≤ 2 ^ (4 * M + 99) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hWQ : (W : ℚ) = 2 * 2 ^ (4 * M + 99) := by
          rw [hW]
          have e : 4 * M + 100 = (4 * M + 99) + 1 := by ring
          rw [e, pow_succ]
          push_cast
          ring
        have hbig : (1 : ℚ) ≤ 2 ^ (4 * M + 99) := one_le_pow₀ (by norm_num)
        linarith only [h3, h4, hWQ, hbig]
      calc (3 / 2 : ℚ) ^ ou ≤ (3 / 2) ^ j * (3 / 2) ^ (M + 6) := h1
      _ < (3 / 2) ^ j * (6 * W - 1) := by
          apply mul_lt_mul_of_pos_left h2 (by positivity)
      _ ≤ Zj := hZjge
    have hru_le : (3 / 2 : ℚ) ^ ou / Zj ≤ (3 / 2) ^ (M + 6) / (6 * W - 1) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hZjpos)
        (by
          have hWQ : (1 : ℚ) ≤ W := by exact_mod_cast hW1
          linarith only [hWQ])]
      have h1 : (3 / 2 : ℚ) ^ ou ≤ (3 / 2) ^ j * (3 / 2) ^ (M + 6) := by
        have h2 : (3 / 2 : ℚ) ^ (j + (M + 6)) = (3 / 2) ^ j * (3 / 2) ^ (M + 6) :=
          pow_add _ _ _
        have h3 : (3 / 2 : ℚ) ^ ou ≤ (3 / 2) ^ (j + (M + 6)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [h2, h3]
      have hWQ : (1 : ℚ) ≤ W := by exact_mod_cast hW1
      nlinarith only [h1, hZjge, h32j,
        mul_nonneg (show (0 : ℚ) ≤ (3 / 2) ^ (M + 6) by positivity)
          (show (0 : ℚ) ≤ (Zj : ℚ) - (3 / 2) ^ j * (6 * W - 1) by linarith only [hZjge]),
        mul_nonneg (show (0 : ℚ) ≤ 6 * (W : ℚ) - 1 by linarith only [hWQ])
          (show (0 : ℚ) ≤ (3 / 2) ^ j * (3 / 2) ^ (M + 6) - (3 / 2) ^ ou by linarith only [h1])]
    have hru_tenth : (3 / 2 : ℚ) ^ ou / Zj ≤ 1 / 10 := by
      refine le_trans hru_le ?_
      rw [div_le_iff₀ (by
        have hWQ : (1 : ℚ) ≤ W := by exact_mod_cast hW1
        linarith only [hWQ] : (0 : ℚ) < 6 * W - 1)]
      have h3 : (3 / 2 : ℚ) ^ (M + 6) ≤ 2 ^ (M + 6) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h4 : (2 : ℚ) ^ (M + 6) ≤ 2 ^ (4 * M + 99) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hWQ : (W : ℚ) = 2 * 2 ^ (4 * M + 99) := by
        rw [hW]
        have e : 4 * M + 100 = (4 * M + 99) + 1 := by ring
        rw [e, pow_succ]
        push_cast
        ring
      have hbig : (1 : ℚ) ≤ 2 ^ (4 * M + 99) := one_le_pow₀ (by norm_num)
      linarith only [h3, h4, hWQ, hbig]
    have hlt := eps_lt hZjpos hyu hupper hau hru_lt
    have hstep : ((3 / 2 : ℚ) ^ ou / Zj) / (1 - (3 / 2) ^ ou / Zj)
        ≤ (10 / 9) * ((3 / 2) ^ (M + 6) / (6 * W - 1)) := by
      have hr0 : (0 : ℚ) ≤ (3 / 2) ^ ou / Zj := by positivity
      have h1 : ((3 / 2 : ℚ) ^ ou / Zj) / (1 - (3 / 2) ^ ou / Zj)
          ≤ (10 / 9) * ((3 / 2) ^ ou / Zj) := by
        rw [div_le_iff₀ (by linarith only [hru_tenth] : (0 : ℚ) < 1 - (3 / 2) ^ ou / Zj)]
        nlinarith only [hr0, hru_tenth]
      nlinarith only [h1, hru_le]
    have hfinal : (10 / 9) * ((3 / 2 : ℚ) ^ (M + 6) / (6 * W - 1)) ≤ etaS M := by
      rw [etaS_eq]
      have hWQ : (W : ℚ) = 2 ^ (4 * M + 100) := by rw [hW]; push_cast; ring
      have hden : (5 : ℚ) * W ≤ 6 * W - 1 := by
        have hWQ1 : (1 : ℚ) ≤ W := by exact_mod_cast hW1
        linarith only [hWQ1]
      have h1 : (10 / 9) * ((3 / 2 : ℚ) ^ (M + 6) / (6 * W - 1))
          ≤ (10 / 9) * ((3 / 2) ^ (M + 6) / (5 * W)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply div_le_div_of_nonneg_left (by positivity) (by
          have hWQ1 : (1 : ℚ) ≤ W := by exact_mod_cast hW1
          linarith only [hWQ1]) hden
      refine le_trans h1 ?_
      rw [← mul_div_assoc, div_le_div_iff₀ (by
        have hWQ1 : (1 : ℚ) ≤ W := by exact_mod_cast hW1
        positivity) (by positivity)]
      have h32 : (3 / 2 : ℚ) ^ (M + 6) = (9 / 4) * (3 / 2) ^ (M + 4) := by
        have e : M + 6 = (M + 4) + 2 := by ring
        rw [e, pow_add]
        norm_num
        ring
      rw [h32, hWQ]
      have hpow : (2 : ℚ) ^ (4 * M + 58) ≤ 2 ^ (4 * M + 100) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith only [hpow, pow_pos (show (0 : ℚ) < (3 / 2 : ℚ) by norm_num) (M + 4),
        pow_pos (show (0 : ℚ) < 2 by norm_num) (4 * M + 58),
        mul_pos (pow_pos (show (0 : ℚ) < (3 / 2 : ℚ) by norm_num) (M + 4))
          (pow_pos (show (0 : ℚ) < 2 by norm_num) (4 * M + 58))]
    linarith only [hlt, hstep, hfinal]
  -- Epsilon lower.
  have heps_l : (al : ℚ) / (3 ^ ol * yl) ≤ etaS M := by
    have hrl_le : (3 / 2 : ℚ) ^ ol / Bp ≤ (27 / 31) * etaS M := by
      rw [etaS_eq]
      rw [div_le_iff₀ (by exact_mod_cast hBppos)]
      have h1 : (3 / 2 : ℚ) ^ ol
          ≤ (27 / 31) * ((3 / 2) ^ (M + 4) / 2 ^ (4 * M + 58)) * Bp := by
        have h2 : (27 / 31 : ℚ) * ((3 / 2) ^ (M + 4) / 2 ^ (4 * M + 58)) * Bp
            ≥ (27 / 31) * ((3 / 2) ^ (M + 4) / 2 ^ (4 * M + 58))
              * ((31 / 27) * 3 ^ op * 2 ^ (4 * M + 99) / 2 ^ p) := by
          apply mul_le_mul_of_nonneg_left hBpge
          positivity
        refine le_trans ?_ h2
        rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ p)]
        have hz : (3 / 2 : ℚ) ^ ol * 2 ^ p
            = 2 ^ ((p : ℤ) - op) * (3 / 2) ^ ((ol : ℤ) - op) * 3 ^ op := by
          rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),
            zpow_sub₀ (by norm_num : (3 / 2 : ℚ) ≠ 0)]
          push_cast
          field_simp
          rw [zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
          have h23op : (2 : ℚ) ^ op * (3 / 2) ^ op = 3 ^ op := by
            rw [← mul_pow]
            norm_num
          linear_combination ((3 / 2 : ℚ) ^ ol * 2 ^ p) * h23op
        rw [hz]
        have hple : (2 : ℚ) ^ ((p : ℤ) - op) ≤ 2 ^ 41 := by
          have h1 : (2 : ℚ) ^ ((p : ℤ) - op) ≤ (2 : ℚ) ^ ((41 : ℕ) : ℤ) := by
            apply zpow_le_zpow_right₀ (by norm_num)
            have : p - op ≤ 41 := hevens
            omega
          rwa [zpow_natCast] at h1
        have hole : (3 / 2 : ℚ) ^ ((ol : ℤ) - op) ≤ (3 / 2) ^ (M + 4) := by
          have h1 : (3 / 2 : ℚ) ^ ((ol : ℤ) - op)
              ≤ (3 / 2) ^ (((M + 4 : ℕ)) : ℤ) := by
            apply zpow_le_zpow_right₀ (by norm_num)
            omega
          rwa [zpow_natCast] at h1
        have hprod : (2 : ℚ) ^ ((p : ℤ) - op) * (3 / 2) ^ ((ol : ℤ) - op)
            ≤ 2 ^ 41 * (3 / 2) ^ (M + 4) :=
          mul_le_mul hple hole (by positivity) (by positivity)
        have hgoal : (27 / 31 : ℚ) * ((3 / 2) ^ (M + 4) / 2 ^ (4 * M + 58))
            * ((31 / 27) * 3 ^ op * 2 ^ (4 * M + 99)) 
            = 2 ^ 41 * (3 / 2) ^ (M + 4) * 3 ^ op := by
          field_simp
          have e : 4 * M + 99 = (4 * M + 58) + 41 := by ring
          rw [e, pow_add]
          ring
        nlinarith only [hprod, hgoal,
          pow_pos (show (0 : ℚ) < 3 by norm_num) op]
      linarith only [h1]
    have hrl_tenth : (3 / 2 : ℚ) ^ ol / Bp ≤ 1 / 10 := by
      nlinarith only [hrl_le, hS, hSpos]
    have hrl_lt : (3 / 2 : ℚ) ^ ol < Bp := by
      have h1 : (3 / 2 : ℚ) ^ ol / Bp ≤ 1 / 10 := hrl_tenth
      rw [div_le_iff₀ (by exact_mod_cast hBppos)] at h1
      nlinarith only [h1, show (0 : ℚ) < Bp by exact_mod_cast hBppos]
    have hlt := eps_lt hBppos hyl hlower hal hrl_lt
    have hr0 : (0 : ℚ) ≤ (3 / 2) ^ ol / Bp := by positivity
    have hstep : ((3 / 2 : ℚ) ^ ol / Bp) / (1 - (3 / 2) ^ ol / Bp)
        ≤ (10 / 9) * ((27 / 31) * etaS M) := by
      have h1 : ((3 / 2 : ℚ) ^ ol / Bp) / (1 - (3 / 2) ^ ol / Bp)
          ≤ (10 / 9) * ((3 / 2) ^ ol / Bp) := by
        rw [div_le_iff₀ (by linarith only [hrl_tenth] : (0 : ℚ) < 1 - (3 / 2) ^ ol / Bp)]
        nlinarith only [hr0, hrl_tenth]
      nlinarith only [h1, hrl_le]
    nlinarith only [hlt, hstep, hSpos]
  -- Delta.
  have hdelta : (ap : ℚ) / (3 ^ op * B) ≤ etaS M := by
    have hap' : (ap : ℚ) < 2 ^ p * (3 / 2) ^ op := by
      have hapQ : (2 : ℚ) ^ op * ap < 2 ^ p * 3 ^ op := by exact_mod_cast hap
      rw [div_pow, ← mul_div_assoc,
        lt_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ op)]
      nlinarith only [hapQ]
    rw [etaS_eq]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (ap : ℚ) * 2 ^ (4 * M + 58)
        < 2 ^ p * (3 / 2) ^ op * 2 ^ (4 * M + 58) :=
      mul_lt_mul_of_pos_right hap' (by positivity)
    have h2 : (2 : ℚ) ^ p * (3 / 2) ^ op * 2 ^ (4 * M + 58)
        ≤ (3 / 2) ^ (M + 4) * (3 ^ op * B) := by
      have hz : (2 : ℚ) ^ p * (3 / 2) ^ op
          = 2 ^ ((p : ℤ) - op) * 3 ^ op := by
        rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), div_pow]
        push_cast
        field_simp
        rw [zpow_natCast, zpow_natCast]
        ring
      rw [hz]
      have hple : (2 : ℚ) ^ ((p : ℤ) - op) ≤ 2 ^ 41 := by
        have h1 : (2 : ℚ) ^ ((p : ℤ) - op) ≤ (2 : ℚ) ^ ((41 : ℕ) : ℤ) := by
          apply zpow_le_zpow_right₀ (by norm_num)
          omega
        rwa [zpow_natCast] at h1
      have h32 : (1 : ℚ) ≤ (3 / 2) ^ (M + 4) := one_le_pow₀ (by norm_num)
      have e : 4 * M + 99 = (4 * M + 58) + 41 := by ring
      have hpow99 : (2 : ℚ) ^ (4 * M + 99) = 2 ^ 41 * 2 ^ (4 * M + 58) := by
        rw [e, pow_add]
        ring
      calc (2 : ℚ) ^ ((p : ℤ) - op) * 3 ^ op * 2 ^ (4 * M + 58)
          ≤ 2 ^ 41 * 3 ^ op * 2 ^ (4 * M + 58) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hple (by positivity)
        _ = 3 ^ op * 2 ^ (4 * M + 99) := by rw [hpow99]; ring
        _ ≤ 3 ^ op * B :=
            mul_le_mul_of_nonneg_left (le_of_lt hBbig) (by positivity)
        _ ≤ (3 / 2) ^ (M + 4) * (3 ^ op * B) := by
            have hpos : (0 : ℚ) ≤ 3 ^ op * B := by positivity
            nlinarith only [h32, hpos]
    linarith only [h1, h2]
  -- `1/(9c)`.
  have h9c : 1 / (9 * (c : ℚ)) ≤ etaS M := by
    rw [etaS_eq]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
    have hcompQ : (B : ℚ) ≤ 1769481 * c := by exact_mod_cast hcomp
    have h32 : (1 : ℚ) ≤ (3 / 2) ^ (M + 4) := one_le_pow₀ (by norm_num)
    have hpow : (2 : ℚ) ^ (4 * M + 58) ≤ 2 ^ (4 * M + 99) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have he : (2 : ℚ) ^ (4 * M + 99) = 2 ^ 41 * 2 ^ (4 * M + 58) := by
      have e : 4 * M + 99 = (4 * M + 58) + 41 := by ring
      rw [e, pow_add]
      ring
    have h9c' : (2 : ℚ) ^ (4 * M + 58) ≤ 9 * c := by
      nlinarith only [hcompQ, hBbig, he, hcQ,
        pow_pos (show (0 : ℚ) < 2 by norm_num) (4 * M + 58)]
    nlinarith only [h9c', h32, hcQ,
      mul_nonneg (show (0 : ℚ) ≤ (3 / 2) ^ (M + 4) - 1 by linarith only [h32])
        (show (0 : ℚ) ≤ 9 * (c : ℚ) by positivity)]
  -- `F_B`.
  have hFB : |((B : ℚ) / Zj) / ((8 / 81) * (2 / 3) ^ j) - 1| ≤ etaS M
      ∧ 1 / 2 ≤ ((B : ℚ) / Zj) / ((8 / 81) * (2 / 3) ^ j)
      ∧ |((B : ℚ) / Zj) / ((8 / 81) * (2 / 3) ^ j) - 1| ≤ 1 / (4 * W) := by
    set T : ℚ := (Zj : ℚ) + 1 with hT
    have hFBid : ((B : ℚ) / Zj) / ((8 / 81) * (2 / 3) ^ j)
        = (T - (3 / 4) * (3 / 2) ^ j) / (T - 1) := by
      have hBQ : 27 * (B : ℚ) + 2 = 16 * W * u := by exact_mod_cast hB
      have hZjQ : T = (3 / 2) ^ j * 6 * W * u := hZj
      have hZj0 : (Zj : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hZjpos
      have hT1 : T - 1 = Zj := by rw [hT]; ring
      rw [hT1]
      field_simp
      have h23 : (2 / 3 : ℚ) ^ j * (3 / 2) ^ j = 1 := by
        rw [← mul_pow]
        norm_num
      have hprod : (2 / 3 : ℚ) ^ j * T = 6 * W * u := by
        rw [hZjQ]
        have h1 : (2 / 3 : ℚ) ^ j * ((3 / 2) ^ j * 6 * W * u)
            = ((2 / 3) ^ j * (3 / 2) ^ j) * (6 * W * u) := by ring
        rw [h1, h23]
        ring
      nlinarith only [hBQ, hprod, h23]
    have hdev : |((B : ℚ) / Zj) / ((8 / 81) * (2 / 3) ^ j) - 1|
        ≤ 1 / (4 * W) := by
      rw [hFBid]
      have hT1 : T - 1 = Zj := by rw [hT]; ring
      have heq : (T - (3 / 4) * (3 / 2) ^ j) / (T - 1) - 1
          = (1 - (3 / 4) * (3 / 2) ^ j) / Zj := by
        rw [hT1]
        field_simp
        ring
      rw [heq, abs_div]
      have hnum : |(1 : ℚ) - (3 / 4) * (3 / 2) ^ j|
          ≤ (3 / 4) * (3 / 2) ^ j := by
        rw [abs_le]
        constructor <;> nlinarith only [h32j]
      have hden : |(Zj : ℚ)| = Zj := abs_of_pos (by exact_mod_cast hZjpos)
      rw [hden]
      rw [div_le_iff₀ (by exact_mod_cast hZjpos)]
      have h1 : (3 / 4 : ℚ) * (3 / 2) ^ j
          ≤ (1 / (4 * W)) * Zj := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by
          have hWQ : (1 : ℚ) ≤ W := by exact_mod_cast hW1
          positivity : (0 : ℚ) < 4 * W)]
        have hWQ1 : (1 : ℚ) ≤ W := by exact_mod_cast hW1
        nlinarith only [hZjge, h32j, hWQ1,
          mul_nonneg (show (0 : ℚ) ≤ (3 / 2) ^ j by positivity)
            (show (0 : ℚ) ≤ (W : ℚ) - 1 by linarith only [hWQ1])]
      linarith only [hnum, h1]
    have h1S : 1 / (4 * (W : ℚ)) ≤ etaS M := by
      rw [etaS_eq]
      rw [div_le_div_iff₀ (by
        have hWQ : (1 : ℚ) ≤ W := by exact_mod_cast hW1
        positivity) (by positivity)]
      have hWQ : (W : ℚ) = 2 ^ (4 * M + 100) := by rw [hW]; push_cast; ring
      rw [hWQ]
      have h32 : (1 : ℚ) ≤ (3 / 2) ^ (M + 4) := one_le_pow₀ (by norm_num)
      have hpow : (2 : ℚ) ^ (4 * M + 58) ≤ 4 * 2 ^ (4 * M + 100) := by
        have h1 : (2 : ℚ) ^ (4 * M + 58) ≤ 2 ^ (4 * M + 100) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith only [h1, pow_pos (show (0 : ℚ) < 2 by norm_num) (4 * M + 100)]
      nlinarith only [h32, hpow,
        mul_nonneg (show (0 : ℚ) ≤ (3 / 2) ^ (M + 4) - 1 by linarith only [h32])
          (show (0 : ℚ) ≤ 4 * (2 : ℚ) ^ (4 * M + 100) by positivity)]
    refine ⟨le_trans hdev h1S, ?_, hdev⟩
    have hWQ : (1 : ℚ) ≤ W := by exact_mod_cast hW1
    have h14 : 1 / (4 * (W : ℚ)) ≤ 1 / 4 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith only [hWQ]
    have := abs_le.mp hdev
    linarith only [this.1, h14]
  refine ⟨heps_u, heps_l, hdelta, hFB.1, h9c, by positivity, by positivity,
    by positivity, hFB.2.1, hFB.2.2, hBpos, hBppos, hZjpos⟩

end CollatzConjecture.BothArmSlopeApplication
