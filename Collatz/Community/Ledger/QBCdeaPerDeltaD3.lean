import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaBox3

/- [lean-e] Stage 3 of lean-8416eebc1ba8: D=3 assembly, abstract
diff form. Cases a=0, d<=a (prod<=1), t=d-a>=10 (tail),
prod<=1, else prod>1 bounds delta<=4 and per-delta a/s ranges
into the finite box. Beta identification is a caller hypothesis,
NOT established. Do-not-submit until Box3 lands. -/

open CollatzConjecture.QBCdeaPerDelta
open CollatzConjecture.QBCdeaPerDeltaBox3

namespace CollatzConjecture.QBCdeaPerDeltaD3

theorem prod_le_of_le {x1 x2 x3 x4 y1 y2 y3 y4 : ℝ}
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3) (h4 : x4 ≤ y4)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
    (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (hy4 : 0 ≤ y4) :
    x1 * x2 * x3 * x4 ≤ y1 * y2 * y3 * y4 := by
  have hy1 : 0 ≤ y1 := le_trans hx1 h1
  apply mul_le_mul _ h4 hx4 (mul_nonneg (mul_nonneg hy1 hy2) hy3)
  apply mul_le_mul _ h3 hx3 (mul_nonneg hy1 hy2)
  exact mul_le_mul h1 h2 hx2 hy1

theorem pow34_le_one (n : ℕ) : (3 / 4 : ℝ) ^ n ≤ 1 := by
  apply pow_le_one₀ <;> norm_num

theorem pow34_le_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (3 / 4 : ℝ) ^ n ≤ 3 / 4 := by
  calc (3 / 4 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ = 3 / 4 := by norm_num

/-- D=3 abstract assembly: max of the three diffs is nonnegative
for delta>=3, thr 3 <= c < 2. -/
theorem max_diff_nonneg_D3 {delta a d s : ℕ} {c : ℝ}
    (hdelta : 3 ≤ delta) (hc1 : thr 3 ≤ c) (hc2 : c < 2) :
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
    have := thr3_pos; linarith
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
  by_cases htail : 10 ≤ t
  · have hP : (3 / 2 : ℝ) ^ 10 ≤ (3 / 2) ^ t :=
      pow_le_pow_right₀ (by norm_num) htail
    have htailineq : (2 / 3) * (thr 3 + 2)
        ≤ thr 3 * (3 / 2) ^ t := by
      have h := tail3
      unfold tailT at h
      exact le_trans h
        (mul_le_mul_of_nonneg_left hP thr3_pos.le)
    have hU : (3 / 2 : ℝ) ^ (a + t) = (3 / 2) ^ a * (3 / 2) ^ t :=
      pow_add _ _ _
    rw [hU]
    have h := diffM_nonneg_of_tail ha1 (by positivity : (0:ℝ) ≤ (3/2)^s)
      thr3_pos hc1 (by
        calc (2 / 3 : ℝ) ≤ (3 / 2) ^ 10 := by norm_num
          _ ≤ (3 / 2) ^ t := hP) htailineq
    exact le_trans h (le_max_right _ _)
  have ht9 : t ≤ 9 := by omega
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
  have htbound : (3 / 2 : ℝ) ^ t ≤ (3 / 2) ^ 9 :=
    pow_le_pow_right₀ (by norm_num) ht9
  -- delta <= 4
  have hdelta4 : delta ≤ 4 := by
    by_contra hcon
    push Not at hcon
    have hdb : (1 / 2 : ℝ) ^ delta ≤ (1 / 2) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
    have hle := prod_le_of_le (pow34_le_of_pos ha1) htbound
      (pow34_le_one s) hdb (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
    norm_num at hle
    linarith
  interval_cases delta
  · -- delta = 3: a <= 5, s <= 4
    have ha5 : a ≤ 5 := by
      by_contra hcon; push Not at hcon
      have hab : (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 6 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
      have hle := prod_le_of_le hab htbound (pow34_le_one s)
        (le_refl ((1 / 2 : ℝ) ^ 3)) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
      norm_num at hle; linarith
    have hs4 : s ≤ 4 := by
      by_contra hcon; push Not at hcon
      have hsb : (3 / 4 : ℝ) ^ s ≤ (3 / 4) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
      have hle := prod_le_of_le (pow34_le_of_pos ha1) htbound hsb
        (le_refl ((1 / 2 : ℝ) ^ 3)) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
      norm_num at hle; linarith
    exact box3_delta3 ha1 ha5 (by omega) (by omega) hs4 hc1 hc2.le
  · -- delta = 4: a <= 3, s <= 2
    have ha3 : a ≤ 3 := by
      by_contra hcon; push Not at hcon
      have hab : (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
      have hle := prod_le_of_le hab htbound (pow34_le_one s)
        (le_refl ((1 / 2 : ℝ) ^ 4)) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
      norm_num at hle; linarith
    have hs2 : s ≤ 2 := by
      by_contra hcon; push Not at hcon
      have hsb : (3 / 4 : ℝ) ^ s ≤ (3 / 4) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcon
      have hle := prod_le_of_le (pow34_le_of_pos ha1) htbound hsb
        (le_refl ((1 / 2 : ℝ) ^ 4)) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity) (by positivity) (by positivity)
      norm_num at hle; linarith
    exact box3_delta4 ha1 ha3 (by omega) (by omega) hs2 hc1 hc2.le

end CollatzConjecture.QBCdeaPerDeltaD3
