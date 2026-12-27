import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaBox10A1
import Collatz.Community.Ledger.QBCdeaPerDeltaBox10A2
import Collatz.Community.Ledger.QBCdeaPerDeltaBox10A3
import Collatz.Community.Ledger.QBCdeaPerDeltaBox10A4
import Collatz.Community.Ledger.QBCdeaPerDeltaBox10A5
import Collatz.Community.Ledger.QBCdeaPerDelta9Stage1
import Collatz.Community.Ledger.QBCdeaPerDeltaD3

/- [lean-e] PREP do-not-submit: D=10 assembly, D9..12 gap chain.
Cases a=0, d<=a, t>=22 tail, prod<=1, else delta<=11 box ranges
[(10, 5, 4), (11, 3, 2)]. Beta identification caller hypothesis, NOT established.
Seq-gated behind Box10 split landings. -/

open CollatzConjecture.QBCdeaPerDelta
open CollatzConjecture.QBCdeaPerDelta9
open CollatzConjecture.QBCdeaPerDeltaBox10A1
open CollatzConjecture.QBCdeaPerDeltaBox10A2
open CollatzConjecture.QBCdeaPerDeltaBox10A3
open CollatzConjecture.QBCdeaPerDeltaBox10A4
open CollatzConjecture.QBCdeaPerDeltaBox10A5
open CollatzConjecture.QBCdeaPerDeltaD3

namespace CollatzConjecture.QBCdeaPerDeltaD10

/-- D=10 abstract assembly: max of the three diffs is nonnegative
for delta>=10, thr9 10 <= c < 2. -/
theorem max_diff_nonneg_D10 {delta a d s : ℕ} {c : ℝ}
    (hdelta : 10 ≤ delta) (hc1 : thr9 10 ≤ c) (hc2 : c < 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + delta))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hA : diffA c (c + 2) ((1 / 2 : ℝ) ^ 0)
        ((1 / 2 : ℝ) ^ (s + delta)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s) = 0 := by
      unfold diffA; norm_num
    rw [hA]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
  have hXlt : (1 / 2 : ℝ) ^ a < 1 := by
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hYlt : (1 / 2 : ℝ) ^ (s + delta) < 1 := by
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hA2 : (0 : ℝ) ≤ c + 2 := by
    have := thr10_pos; linarith
  -- prod in factored form when d = a + t
  by_cases hda : d ≤ a
  · -- prod <= 1 case
    have hprod : (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ s
        * (1 / 2) ^ (s + delta) ≤ 1 := by
      have h1 : (1 / 2 : ℝ) ^ a * (3 / 2) ^ d ≤ (3 / 4) ^ a := by
        have hle : (3 / 2 : ℝ) ^ d ≤ (3 / 2) ^ a :=
          pow_le_pow_right₀ (by norm_num) hda
        calc (1 / 2 : ℝ) ^ a * (3 / 2) ^ d
            ≤ (1 / 2) ^ a * (3 / 2) ^ a :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (3 / 4) ^ a := by rw [← mul_pow]; norm_num
      have h2 : (3 / 2 : ℝ) ^ s * (1 / 2) ^ (s + delta)
          = (3 / 4) ^ s * (1 / 2) ^ delta := by
        rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
      have h3 : (3 / 2 : ℝ) ^ s * (1 / 2) ^ (s + delta) ≤ 1 := by
        rw [h2]
        calc (3 / 4 : ℝ) ^ s * (1 / 2) ^ delta ≤ 1 * 1 :=
              mul_le_mul (pow34_le_one s)
                (by apply pow_le_one₀ <;> norm_num)
                (by positivity) (by norm_num)
          _ = 1 := by norm_num
      calc (1 / 2 : ℝ) ^ a * (3 / 2) ^ d * (3 / 2) ^ s
            * (1 / 2) ^ (s + delta)
          = ((1 / 2) ^ a * (3 / 2) ^ d)
            * ((3 / 2) ^ s * (1 / 2) ^ (s + delta)) := by ring
        _ ≤ (3 / 4) ^ a * 1 :=
            mul_le_mul h1 h3 (by positivity) (by positivity)
        _ ≤ 1 := by
            have := pow34_le_one a; linarith
    have h := max_diff_nonneg_of_prod_le_one (c := c) hA2 (by positivity)
      hXlt hYlt hprod
    exact le_trans h (le_max_left _ _)
  -- a < d, t = d - a >= 1
  obtain ⟨t, rfl⟩ : ∃ t, d = a + t := ⟨d - a, by omega⟩
  have ht1 : 1 ≤ t := by omega
  by_cases htail : 22 ≤ t
  · have hP : (3 / 2 : ℝ) ^ 22 ≤ (3 / 2) ^ t :=
      pow_le_pow_right₀ (by norm_num) htail
    have htailineq : (2 / 3) * (thr9 10 + 2)
        ≤ thr9 10 * (3 / 2) ^ t := by
      have h := tail10
      unfold tailT9 at h
      exact le_trans h
        (mul_le_mul_of_nonneg_left hP thr10_pos.le)
    have hU : (3 / 2 : ℝ) ^ (a + t) = (3 / 2) ^ a * (3 / 2) ^ t :=
      pow_add _ _ _
    rw [hU]
    have h := diffM_nonneg_of_tail ha1 (by positivity : (0:ℝ) ≤ (3/2)^s)
      thr10_pos hc1 (by
        calc (2 / 3 : ℝ) ≤ (3 / 2) ^ 22 := by norm_num
          _ ≤ (3 / 2) ^ t := hP) htailineq
    exact le_trans h (le_max_right _ _)
  have ht9 : t ≤ 21 := by omega
  by_cases hprod : (1 / 2 : ℝ) ^ a * (3 / 2) ^ (a + t) * (3 / 2) ^ s
      * (1 / 2) ^ (s + delta) ≤ 1
  · have h := max_diff_nonneg_of_prod_le_one (c := c) hA2 (by positivity)
      hXlt hYlt hprod
    exact le_trans h (le_max_left _ _)
  push Not at hprod
  -- factored prod
  have hfact : (1 / 2 : ℝ) ^ a * (3 / 2) ^ (a + t) * (3 / 2) ^ s
      * (1 / 2) ^ (s + delta)
      = (3 / 4) ^ a * (3 / 2) ^ t * (3 / 4) ^ s * (1 / 2) ^ delta := by
    have e1 : (1 / 2 : ℝ) ^ a * (3 / 2) ^ a = (3 / 4) ^ a := by
      rw [← mul_pow]; norm_num
    have e2 : (3 / 2 : ℝ) ^ s * (1 / 2) ^ s = (3 / 4) ^ s := by
      rw [← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ a * (3 / 2) ^ (a + t) * (3 / 2) ^ s
          * (1 / 2) ^ (s + delta)
        = ((1 / 2) ^ a * (3 / 2) ^ a) * (3 / 2) ^ t
          * (((3 / 2) ^ s * (1 / 2) ^ s) * (1 / 2) ^ delta) := by
          rw [pow_add, pow_add]; ring
      _ = (3 / 4) ^ a * (3 / 2) ^ t * (3 / 4) ^ s * (1 / 2) ^ delta := by
          rw [e1, e2]; ring
  rw [hfact] at hprod
  have htbound : (3 / 2 : ℝ) ^ t ≤ (3 / 2) ^ 21 :=
    pow_le_pow_right₀ (by norm_num) ht9
  -- delta <= 11
  have hdelta4 : delta ≤ 11 := by
    by_contra hcon
    push Not at hcon
    have hdb : (1 / 2 : ℝ) ^ delta ≤ (1 / 2) ^ 12 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
    have hle := prod_le_of_le (pow34_le_of_pos ha1) htbound
      (pow34_le_one s) hdb (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
    norm_num at hle
    linarith
  interval_cases delta
  · -- delta = 10: a <= 5, s <= 4
    have ha5 : a ≤ 5 := by
      by_contra hcon; push Not at hcon
      have hab : (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 6 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
      have hle := prod_le_of_le hab htbound (pow34_le_one s)
        (le_refl ((1 / 2 : ℝ) ^ 10)) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
      norm_num at hle; linarith
    have hs4 : s ≤ 4 := by
      by_contra hcon; push Not at hcon
      have hsb : (3 / 4 : ℝ) ^ s ≤ (3 / 4) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
      have hle := prod_le_of_le (pow34_le_of_pos ha1) htbound hsb
        (le_refl ((1 / 2 : ℝ) ^ 10)) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
      norm_num at hle; linarith
    interval_cases a
    · exact box10_delta10_a1 (by omega) (by omega) hs4 hc1 hc2.le
    · exact box10_delta10_a2 (by omega) (by omega) hs4 hc1 hc2.le
    · exact box10_delta10_a3 (by omega) (by omega) hs4 hc1 hc2.le
    · exact box10_delta10_a4 (by omega) (by omega) hs4 hc1 hc2.le
    · exact box10_delta10_a5 (by omega) (by omega) hs4 hc1 hc2.le
  · -- delta = 11: a <= 3, s <= 2
    have ha3 : a ≤ 3 := by
      by_contra hcon; push Not at hcon
      have hab : (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
      have hle := prod_le_of_le hab htbound (pow34_le_one s)
        (le_refl ((1 / 2 : ℝ) ^ 11)) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
      norm_num at hle; linarith
    have hs2 : s ≤ 2 := by
      by_contra hcon; push Not at hcon
      have hsb : (3 / 4 : ℝ) ^ s ≤ (3 / 4) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
      have hle := prod_le_of_le (pow34_le_of_pos ha1) htbound hsb
        (le_refl ((1 / 2 : ℝ) ^ 11)) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
      norm_num at hle; linarith
    interval_cases a
    · exact box10_delta11_a1 (by omega) (by omega) hs2 hc1 hc2.le
    · exact box10_delta11_a2 (by omega) (by omega) hs2 hc1 hc2.le
    · exact box10_delta11_a3 (by omega) (by omega) hs2 hc1 hc2.le

end CollatzConjecture.QBCdeaPerDeltaD10
