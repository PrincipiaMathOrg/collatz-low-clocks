import Mathlib

/-!
# Weighted word-shadow assembly

lean-g, 2026-12-16, lean-081581a4543b.

Abstract finite form of thinking-c n-c9b2b6219d sec.1.  With
`p = log 2 / log 3`, `c = p * (1 - p)` and the V sandwich
`max x c <= V x <= x + p` taken as hypothesis where needed:

(a) the V-ratio bound `(x + d) / max x c <= 1 + max d 0 / c` for
    `x > 0`, `c > 0` (and its sandwich form
    `V (x + d) / V x <= 1 + max (d + p) 0 / c` under the sandwich
    hypotheses at `x` and `x + d`);
(b) if every word in a finite set `W` satisfies
    `P (follow w and S_s) <= w_w * P (S_{s-R})` with `w_w >= 0`,
    the union probability is at most the sum of the per-word
    probabilities, and `P (S_s) >= theta ^ R * P (S_{s-R})` with
    `theta > 0`, then
    `P (union_w follow w | S_s) <= (sum_w w_w) / theta ^ R`,
    where the conditional probability is the quotient
    `P (union and S_s) / P (S_s)`.
    The concrete weight `rho ^ R * (1 + max (R * (m - p) + p) 0 / c)`
    is nonnegative for `rho >= 0`, `c > 0`, and the finite
    cycle-word sum value `5.88e-6` at `R = 36` enters only as the
    explicit hypothesis `sum_w w_w <= 588 / 100000000` in the
    corollary; the cycle enumeration is not redone here.

Scope: abstract finite assembly only.  This proves no per-word
probability bound, no geometric theta bound, no cycle-word sum
value, and no flag, S-cover/StepOnS, Q(B), callback or ChartAsk
claim.
-/

namespace CollatzConjecture.WeightedWordShadow

/-- (a) V-ratio bound: `(x + d) / max x c <= 1 + max d 0 / c`. -/
theorem v_ratio_le {x c d : ℝ} (hx : 0 < x) (hc : 0 < c) :
    (x + d) / max x c ≤ 1 + max d 0 / c := by
  have hmax_pos : 0 < max x c := lt_of_lt_of_le hx (le_max_left x c)
  have hmax_ge_x : x ≤ max x c := le_max_left x c
  have hmax_ge_c : c ≤ max x c := le_max_right x c
  have hd : d ≤ max d 0 := le_max_left d 0
  have hd0 : 0 ≤ max d 0 := le_max_right d 0
  have h1 : x / max x c ≤ 1 := by
    rw [div_le_one hmax_pos]
    exact hmax_ge_x
  have h2 : d / max x c ≤ max d 0 / c := by
    rcases le_total d 0 with hdneg | hdpos
    · have hleft : d / max x c ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hdneg hmax_pos.le
      have hright : 0 ≤ max d 0 / c := div_nonneg hd0 hc.le
      linarith
    · have hmaxd : max d 0 = d := max_eq_left hdpos
      rw [hmaxd]
      exact div_le_div_of_nonneg_left hdpos hc hmax_ge_c
  have hsplit : (x + d) / max x c = x / max x c + d / max x c := by
    rw [add_div]
  rw [hsplit]
  linarith

/-- Sandwich form of (a): under `max x c <= V x` and
`V (x + d) <= x + d + p`, the ratio `V (x + d) / V x` is at most
`1 + max (d + p) 0 / c`.  Note the numerator shift is `d + p`, not
`d`: the upper sandwich at `x + d` costs the extra `p`. -/
theorem v_sandwich_ratio_le {V : ℝ → ℝ} {x c d p : ℝ}
    (hx : 0 < x) (hc : 0 < c)
    (hlo : max x c ≤ V x) (hhi : V (x + d) ≤ x + d + p) :
    V (x + d) / V x ≤ 1 + max (d + p) 0 / c := by
  have hmax_pos : 0 < max x c := lt_of_lt_of_le hx (le_max_left x c)
  have hVx_pos : 0 < V x := lt_of_lt_of_le hmax_pos hlo
  rcases le_total (x + d + p) 0 with hneg | hpos
  · have hleft : V (x + d) / V x ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hVx_pos.le
      linarith
    have hright : (0 : ℝ) ≤ 1 + max (d + p) 0 / c := by
      have h : 0 ≤ max (d + p) 0 / c :=
        div_nonneg (le_max_right _ 0) hc.le
      linarith
    linarith
  · have hnum : V (x + d) / V x ≤ (x + d + p) / V x := by
      rw [div_le_div_iff₀ hVx_pos hVx_pos]
      exact mul_le_mul_of_nonneg_right hhi hVx_pos.le
    have hden : (x + d + p) / V x ≤ (x + d + p) / max x c :=
      div_le_div_of_nonneg_left hpos hmax_pos hlo
    have heq : x + d + p = x + (d + p) := by ring
    rw [heq] at hnum hden
    have hstep2 : (x + (d + p)) / max x c ≤ 1 + max (d + p) 0 / c :=
      v_ratio_le hx hc
    exact le_trans hnum (le_trans hden hstep2)

/-- The concrete word weight is nonnegative. -/
theorem word_weight_nonneg {rho c m p : ℝ} {R : ℕ}
    (hrho : 0 ≤ rho) (hc : 0 < c) :
    0 ≤ rho ^ R * (1 + max ((R : ℝ) * (m - p) + p) 0 / c) := by
  apply mul_nonneg (pow_nonneg hrho R)
  have h : 0 ≤ max ((R : ℝ) * (m - p) + p) 0 / c :=
    div_nonneg (le_max_right _ 0) hc.le
  linarith

/-- (b) Abstract finite weighted union assembly.  `a i` is
`P (follow i and S_s)`, `w i` the word weight, `Ps = P (S_s)`,
`PsR = P (S_{s-R})`, and `Punion = P (union_i follow i and S_s)`.
The conclusion is the conditional bound with the conditional
probability written as the quotient `Punion / Ps`. -/
theorem weighted_union_conditional_le {ι : Type*} {W : Finset ι}
    {a w : ι → ℝ} {Punion Ps PsR theta : ℝ} {R : ℕ}
    (htheta : 0 < theta) (hPs : 0 < Ps) (hPsR : 0 ≤ PsR)
    (hw : ∀ i ∈ W, 0 ≤ w i)
    (ha : ∀ i ∈ W, a i ≤ w i * PsR)
    (hunion : Punion ≤ ∑ i ∈ W, a i)
    (hgeom : theta ^ R * PsR ≤ Ps) :
    Punion / Ps ≤ (∑ i ∈ W, w i) / theta ^ R := by
  have hsum_w_nonneg : 0 ≤ ∑ i ∈ W, w i := Finset.sum_nonneg hw
  have htheta_pow_pos : 0 < theta ^ R := pow_pos htheta R
  have hsum_le : (∑ i ∈ W, a i) ≤ (∑ i ∈ W, w i) * PsR := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum ha
  have hPunion_le : Punion ≤ (∑ i ∈ W, w i) * PsR := le_trans hunion hsum_le
  rw [div_le_div_iff₀ hPs htheta_pow_pos]
  have hkey : (∑ i ∈ W, w i) * PsR * theta ^ R
      ≤ (∑ i ∈ W, w i) * Ps := by
    have h := mul_le_mul_of_nonneg_left hgeom hsum_w_nonneg
    have heq : (∑ i ∈ W, w i) * (theta ^ R * PsR)
        = (∑ i ∈ W, w i) * PsR * theta ^ R := by ring
    rw [heq] at h
    exact h
  calc Punion * theta ^ R
      ≤ ((∑ i ∈ W, w i) * PsR) * theta ^ R :=
        mul_le_mul_of_nonneg_right hPunion_le htheta_pow_pos.le
    _ = (∑ i ∈ W, w i) * PsR * theta ^ R := by ring
    _ ≤ (∑ i ∈ W, w i) * Ps := hkey

/-- Corollary with the finite cycle-word sum value as an explicit
hypothesis: if `sum_w w_w <= 588 / 100000000` (the `5.88e-6`
value at `R = 36`, not proved here) then the conditional
probability is at most `(588 / 100000000) / theta ^ R`. -/
theorem weighted_union_conditional_le_of_sum_le {ι : Type*}
    {W : Finset ι} {a w : ι → ℝ} {Punion Ps PsR theta : ℝ} {R : ℕ}
    (htheta : 0 < theta) (hPs : 0 < Ps) (hPsR : 0 ≤ PsR)
    (hw : ∀ i ∈ W, 0 ≤ w i)
    (ha : ∀ i ∈ W, a i ≤ w i * PsR)
    (hunion : Punion ≤ ∑ i ∈ W, a i)
    (hgeom : theta ^ R * PsR ≤ Ps)
    (hsum : (∑ i ∈ W, w i) ≤ 588 / 100000000) :
    Punion / Ps ≤ (588 / 100000000) / theta ^ R := by
  have hmain := weighted_union_conditional_le htheta hPs hPsR hw ha
    hunion hgeom
  have htheta_pow_pos : 0 < theta ^ R := pow_pos htheta R
  have hdiv : (∑ i ∈ W, w i) / theta ^ R
      ≤ (588 / 100000000) / theta ^ R := by
    rw [div_le_div_iff₀ htheta_pow_pos htheta_pow_pos]
    exact mul_le_mul_of_nonneg_right hsum htheta_pow_pos.le
  linarith

end CollatzConjecture.WeightedWordShadow
