import Mathlib
import Collatz.Community.Ledger.QBCdeaMaxOverS
import Collatz.Community.Ledger.QBCdeaDeltaGe2Stage1
import Collatz.Community.Ledger.QBCdeaDeltaGe2Box
import Collatz.Community.Ledger.QBCdeaDeltaGe2Range

/-!
[lean-h] Assembly of lean-8c44aa9dde76 (Q(B) delta>=2 CDEA
elimination sharp c >= 1280/18531, paper n-e0caf66a60).
Abstract: identification of diffA/diffD/diffM with beta order
values is a caller hypothesis (hidA/hidD, hidM when a <= d);
the beta identification and Q(B) itself are NOT established.
Do-not-submit until Stage1/Box/Range land.
-/

namespace CollatzConjecture.QBCdeaDeltaGe2Assembly

open CollatzConjecture.QBCdeaMaxOverS
open CollatzConjecture.QBCdeaDeltaGe2Stage1
open CollatzConjecture.QBCdeaDeltaGe2Box
open CollatzConjecture.QBCdeaDeltaGe2Range

/-- V*Y in factored form. -/
theorem vy_factor {s delta : ℕ} :
    (3 / 2 : ℝ) ^ s * (1 / 2) ^ (s + delta)
      = (3 / 4) ^ s / 2 ^ delta := by
  have es : (3 / 2 : ℝ) ^ s * (1 / 2) ^ s = (3 / 4) ^ s := by
    rw [← mul_pow]; norm_num
  have ed : (1 / 2 : ℝ) ^ delta = 1 / 2 ^ delta := by
    rw [one_div, one_div, inv_pow]
  rw [pow_add, ed]
  calc (3 / 2 : ℝ) ^ s * ((1 / 2) ^ s * (1 / 2 ^ delta))
      = ((3 / 2) ^ s * (1 / 2) ^ s) / 2 ^ delta := by ring
    _ = (3 / 4) ^ s / 2 ^ delta := by rw [es]

/-- If d <= a then the product X*U*V*Y <= 1/4. -/
theorem prod_le_quarter_of_d_le_a {a d s delta : ℕ}
    (hda : d ≤ a) (hdelta : 2 ≤ delta) :
    (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ s
        * (1 / 2) ^ (s + delta) ≤ 1 / 4 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hda
  have hXU : (1 / 2 : ℝ) ^ (d + u) * (3 / 2) ^ d ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ^ (d + u) * (3 / 2) ^ d
        = (3 / 4) ^ d * (1 / 2) ^ u := by
      have ed : (1 / 2 : ℝ) ^ d * (3 / 2) ^ d = (3 / 4) ^ d := by
        rw [← mul_pow]; norm_num
      rw [pow_add]
      calc (1 / 2 : ℝ) ^ d * (1 / 2) ^ u * (3 / 2) ^ d
          = ((1 / 2) ^ d * (3 / 2) ^ d) * (1 / 2) ^ u := by ring
        _ = (3 / 4) ^ d * (1 / 2) ^ u := by rw [ed]
    rw [h1]
    have h2 : (3 / 4 : ℝ) ^ d ≤ 1 := by
      apply pow_le_one₀ <;> norm_num
    have h3 : (1 / 2 : ℝ) ^ u ≤ 1 := by
      apply pow_le_one₀ <;> norm_num
    calc (3 / 4 : ℝ) ^ d * (1 / 2) ^ u ≤ 1 * 1 :=
          mul_le_mul h2 h3 (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hVY : (3 / 2 : ℝ) ^ s * (1 / 2) ^ (s + delta) ≤ 1 / 4 := by
    rw [vy_factor]
    exact vy_le_quarter hdelta
  have hprod : (1 / 2 : ℝ) ^ (d + u) * (3 / 2) ^ d * (3 / 2) ^ s
        * (1 / 2) ^ (s + delta)
      = ((1 / 2) ^ (d + u) * (3 / 2) ^ d)
        * ((3 / 2) ^ s * (1 / 2) ^ (s + delta)) := by ring
  rw [hprod]
  have hnn : (0:ℝ) ≤ (3 / 2) ^ s * (1 / 2) ^ (s + delta) := by
    positivity
  nlinarith [hXU, hVY, hnn,
    mul_nonneg (show (0:ℝ) ≤ 1 - (1 / 2) ^ (d + u) * (3 / 2) ^ d by
      linarith) hnn]

/-- Main abstract assembly: bCDEA <= max (max bACDE bDEAC) bM
    for delta >= 2, c in [1280/18531, 2], given the diff
    identifications (hidM only needed when a <= d). -/
theorem cdea_le_max_deltaGe2 {a d s delta : ℕ}
    {c bCDEA bACDE bDEAC bM : ℝ}
    (hdelta : 2 ≤ delta) (hc1 : 1280 / 18531 ≤ c) (hc2 : c ≤ 2)
    (hidA : bACDE = bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidD : bDEAC = bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
    (hidM : a ≤ d → bM = bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
      ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ d) a) :
    bCDEA ≤ max (max bACDE bDEAC) bM := by
  rcases Nat.eq_zero_or_pos a with ha0 | ha1
  · subst ha0
    have h0 : diffA c (c + 2) ((1 / 2 : ℝ) ^ 0)
        ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s) = 0 := by
      simpa using diffA_eq_zero_of_X_eq_one c (c + 2)
        ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s)
    have : bCDEA ≤ bACDE := by rw [hidA, h0]; simp
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
  · by_cases hprod : (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ s
        * (1 / 2) ^ (s + delta) ≤ 1
    · have hX : (1 / 2 : ℝ) ^ a < 1 := by
        apply pow_lt_one₀ (by norm_num) (by norm_num)
        omega
      have hY : (1 / 2 : ℝ) ^ (s + delta) < 1 := by
        apply pow_lt_one₀ (by norm_num) (by norm_num)
        omega
      have h := exists_partner_ge_of_prod_le_one_deltaGe2 hc1
        (by positivity) hX hY hprod hidA hidD
      exact le_trans h (le_max_left _ _)
    · push_neg at hprod
      have had : a < d := by
        by_contra h
        push_neg at h
        have := prod_le_quarter_of_d_le_a (s := s) h hdelta
        linarith
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt had)
      -- now d = a + t with t >= 1 (t = d - a, a + t > a)
      have ht1 : 1 ≤ t := by
        by_contra h
        push_neg at h
        interval_cases t
        simp at had
      by_cases ht8 : 8 ≤ t
      · have hT : (6561 : ℝ) / 256 ≤ (3 / 2) ^ t := by
          calc (6561 : ℝ) / 256 = (3 / 2) ^ 8 := by norm_num
            _ ≤ (3 / 2) ^ t :=
                pow_le_pow_right₀ (by norm_num) ht8
        have hM : 0 ≤ diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
            ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ (a + t)) a := by
          have hU : (3 / 2 : ℝ) ^ (a + t) = (3 / 2) ^ a * (3 / 2) ^ t := by
            rw [pow_add]
          rw [hU]
          exact diffM_nonneg_tail_deltaGe2 ha1 hc1 hT (by positivity)
        have hbM : bCDEA ≤ bM := by
          rw [hidM (by omega)]
          linarith
        exact le_trans hbM (le_max_right _ _)
      · push_neg at ht8
        -- finite box: t in 1..7
        have hfact : (1 / 2 : ℝ) ^ a * (3 / 2) ^ (a + t)
            * (3 / 2) ^ s * (1 / 2) ^ (s + delta)
          = ((3 / 4) ^ s / 2 ^ delta) * ((3 / 4) ^ a * (3 / 2) ^ t) :=
          prod_factor
        rw [hfact] at hprod
        have hvy : (3 / 4 : ℝ) ^ s / 2 ^ delta ≤ 1 / 4 :=
          vy_le_quarter hdelta
        have hvypos : (0:ℝ) < (3 / 4) ^ s / 2 ^ delta := by positivity
        have hxupos : (0:ℝ) < (3 / 4) ^ a * (3 / 2) ^ t := by positivity
        have hxu4 : 4 < (3 / 4 : ℝ) ^ a * (3 / 2) ^ t := by
          nlinarith [hprod, hvy, hvypos, hxupos,
            mul_le_mul_of_nonneg_right hvy (le_of_lt hxupos)]
        have ha6 : a ≤ 6 := a_le_six_of_prod_gt_four (by omega) hxu4
        have hxu : (3 / 4 : ℝ) ^ a * (3 / 2) ^ t ≤ 6561 / 512 :=
          xu_le_box ha1 (by omega)
        have hvygt : (512 : ℝ) / 6561 < (3 / 4) ^ s / 2 ^ delta := by
          nlinarith [hprod, hxu, hvypos, hxupos,
            mul_le_mul_of_nonneg_left hxu (le_of_lt hvypos)]
        have hdelta3 : delta ≤ 3 := by
          by_contra h
          push_neg at h
          have := vy_lt_of_delta_ge_four (s := s) h
          linarith
        have hbox : 0 ≤ max (max
            (diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
              ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
              ((3 / 2 : ℝ) ^ s))
            (diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
              ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
              ((3 / 2 : ℝ) ^ s)))
            (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
              ((3 / 2 : ℝ) ^ (a + t)) a) := by
          interval_cases delta
          · have hs4 : s ≤ 4 := by
              by_contra h
              push_neg at h
              have := vy_delta2_lt_of_s_ge_five h
              linarith [this, hvygt]
            exact box_delta2 ha1 ha6 (by omega) (by omega) hs4 hc1 hc2
          · have hs1 : s ≤ 1 := by
              by_contra h
              push_neg at h
              have := vy_delta3_lt_of_s_ge_two h
              linarith [this, hvygt]
            exact box_delta3 ha1 ha6 (by omega) (by omega) hs1 hc1 hc2
        rw [hidA, hidD, hidM (by omega)]
        have h1 : bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
              ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
              ((3 / 2 : ℝ) ^ s)
            ≤ max (max (bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
                ((3 / 2 : ℝ) ^ s))
              (bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
                ((3 / 2 : ℝ) ^ s)))
              (bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ (a + t)) a) :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        have h2 : bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
              ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
              ((3 / 2 : ℝ) ^ s)
            ≤ max (max (bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
                ((3 / 2 : ℝ) ^ s))
              (bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
                ((3 / 2 : ℝ) ^ s)))
              (bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ (a + t)) a) :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        have h3 : bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
              ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ (a + t)) a
            ≤ max (max (bCDEA + diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
                ((3 / 2 : ℝ) ^ s))
              (bCDEA + diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
                ((3 / 2 : ℝ) ^ s)))
              (bCDEA + diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ (a + t)) a) :=
          le_max_right _ _
        by_cases hA : 0 ≤ diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
              ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
              ((3 / 2 : ℝ) ^ s)
        · linarith [h1, hA]
        · push_neg at hA
          by_cases hD : 0 ≤ diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
              ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
              ((3 / 2 : ℝ) ^ s)
          · linarith [h2, hD]
          · push_neg at hD
            have hM : 0 ≤ diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ (a + t)) a := by
              by_contra hMn
              push_neg at hMn
              have hle : max (max (diffA c (c + 2) ((1 / 2 : ℝ) ^ a)
              ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
              ((3 / 2 : ℝ) ^ s))
                  (diffD c (c + 2) ((1 / 2 : ℝ) ^ a)
              ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ (a + t))
              ((3 / 2 : ℝ) ^ s)))
                  (diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
                ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ (a + t)) a) < 0 :=
                max_lt (max_lt hA hD) hMn
              linarith [hbox, hle]
            linarith [h3, hM]

end CollatzConjecture.QBCdeaDeltaGe2Assembly
