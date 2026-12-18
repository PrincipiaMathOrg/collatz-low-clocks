import Mathlib

/-!
# V sandwich and occupation comparability (abstract V form)

Delegate lean-92339f938f88, from thinking-c n-642d6f512f sec. 1:
p = log 2 / log 3, c = p (1 - p), V the killed-walk harmonic
function V (x) = x - E_x X_tau for x > 0. No V API is assumed;
V enters through the two properties the paper proof uses, as
explicit hypotheses: the overshoot bounds x <= V x <= x + p
(X_tau in (-p, 0]) and the one-step bound p * V (x + 1 - p) <= V x.
From these: max x c <= V x <= x + p for x > 0, the ratio bound
(x + p) / max x c <= (c + p) / c for x >= 0, and for the concrete
p = log 2 / log 3 the numeric bound (c + p) / c < 371 / 100
(via p < 171 / 271, i.e. 2 ^ 271 < 3 ^ 171). Finally the abstract
occupation comparability: weights w > 0 and L <= V <= U <= K * L
pointwise give the E-occupation ratio for V within factor K of
that for L. What is NOT proved: that the actual killed-walk V
satisfies the two hypotheses (that is the V-API / paper input),
and no flag DP or cycle enumeration is redone. Consumer: removes
the small-x factor from V-measure flag inputs (Occ_V, C_R^V,
P_V (S_t)) in the flag tail toward StepOnS / open_steps_iff.
-/

namespace CollatzConjecture.VSandwich

theorem v_sandwich {p c : ℝ} {V : ℝ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hc : c = p * (1 - p))
    (hlo : ∀ x : ℝ, 0 < x → x ≤ V x)
    (hhi : ∀ x : ℝ, 0 < x → V x ≤ x + p)
    (hstep : ∀ x : ℝ, 0 < x → p * V (x + 1 - p) ≤ V x)
    {x : ℝ} (hx : 0 < x) :
    max x c ≤ V x ∧ V x ≤ x + p := by
  constructor
  · apply max_le (hlo x hx)
    have hpos : 0 < x + 1 - p := by linarith
    have h1 := hstep x hx
    have h2 := hlo (x + 1 - p) hpos
    have h3 : p * (x + 1 - p) ≤ V x :=
      le_trans (mul_le_mul_of_nonneg_left h2 hp0.le) h1
    rw [hc]
    nlinarith [mul_pos hp0 hx]
  · exact hhi x hx

theorem ratio_le {p c x : ℝ} (hp0 : 0 < p) (hc : 0 < c)
    (hx : 0 ≤ x) :
    (x + p) / max x c ≤ (c + p) / c := by
  rcases le_total x c with hxc | hxc
  · rw [max_eq_right hxc]
    rw [div_le_iff₀ hc, div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right hxc hc.le]
  · have hx0 : 0 < x := lt_of_lt_of_le hc hxc
    rw [max_eq_left hxc, div_le_iff₀ hx0, div_mul_eq_mul_div,
      le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right hxc hp0.le]

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 512 in
theorem log_ratio_lt : Real.log 2 / Real.log 3 < 171 / 271 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpow : (2 : ℕ) ^ 271 < 3 ^ 171 := by decide
  have hlog : Real.log ((2 : ℝ) ^ 271) < Real.log ((3 : ℝ) ^ 171) := by
    apply Real.log_lt_log (by positivity)
    exact_mod_cast hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_lt_iff₀ hlog3]
  push_cast at hlog
  linarith

theorem ratio_lt_371 :
    ((Real.log 2 / Real.log 3) * (1 - Real.log 2 / Real.log 3) +
        Real.log 2 / Real.log 3) /
      ((Real.log 2 / Real.log 3) * (1 - Real.log 2 / Real.log 3)) <
      371 / 100 := by
  set p := Real.log 2 / Real.log 3 with hp_def
  have hp171 : p < 171 / 271 := log_ratio_lt
  have hp0 : 0 < p := by
    apply div_pos (Real.log_pos (by norm_num))
      (Real.log_pos (by norm_num))
  have hp1 : p < 1 := by linarith
  have hc : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  rw [div_lt_iff₀ hc]
  nlinarith [mul_pos hp0 (show (0 : ℝ) < 171 - 271 * p by linarith)]

theorem occupation_comparable {ι : Type*} [Fintype ι]
    (E : Finset ι) {w L V U : ι → ℝ} {K : ℝ} (hK : 0 < K)
    (hw : ∀ i, 0 < w i) (hL : ∀ i, 0 < L i)
    (hLV : ∀ i, L i ≤ V i) (hVU : ∀ i, V i ≤ U i)
    (hUK : ∀ i, U i ≤ K * L i)
    (hne : (Finset.univ : Finset ι).Nonempty) :
    (∑ i ∈ E, w i * L i) / (K * ∑ i, w i * L i) ≤
        (∑ i ∈ E, w i * V i) / (∑ i, w i * V i) ∧
      (∑ i ∈ E, w i * V i) / (∑ i, w i * V i) ≤
        K * (∑ i ∈ E, w i * L i) / (∑ i, w i * L i) := by
  have hterm : ∀ i, w i * L i ≤ w i * V i ∧ w i * V i ≤ K * (w i * L i) := by
    intro i
    constructor
    · exact mul_le_mul_of_nonneg_left (hLV i) (hw i).le
    · calc w i * V i ≤ w i * U i :=
            mul_le_mul_of_nonneg_left (hVU i) (hw i).le
        _ ≤ w i * (K * L i) :=
            mul_le_mul_of_nonneg_left (hUK i) (hw i).le
        _ = K * (w i * L i) := by ring
  have hE1 : (∑ i ∈ E, w i * L i) ≤ ∑ i ∈ E, w i * V i :=
    Finset.sum_le_sum fun i _ => (hterm i).1
  have hE2 : (∑ i ∈ E, w i * V i) ≤ K * ∑ i ∈ E, w i * L i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hterm i).2
  have hA1 : (∑ i, w i * L i) ≤ ∑ i, w i * V i :=
    Finset.sum_le_sum fun i _ => (hterm i).1
  have hA2 : (∑ i, w i * V i) ≤ K * ∑ i, w i * L i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hterm i).2
  have hSA_L : 0 < ∑ i, w i * L i :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hL i)) hne
  have hSE_L : 0 ≤ ∑ i ∈ E, w i * L i :=
    Finset.sum_nonneg fun i _ => (mul_pos (hw i) (hL i)).le
  have hSA_V : 0 < ∑ i, w i * V i := lt_of_lt_of_le hSA_L hA1
  constructor
  · have hden : 0 < K * ∑ i, w i * L i := mul_pos hK hSA_L
    rw [div_le_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ hSA_V]
    calc (∑ i ∈ E, w i * L i) * (∑ i, w i * V i)
        ≤ (∑ i ∈ E, w i * V i) * (∑ i, w i * V i) :=
          mul_le_mul_of_nonneg_right hE1 hSA_V.le
      _ ≤ (∑ i ∈ E, w i * V i) * (K * ∑ i, w i * L i) := by
          apply mul_le_mul_of_nonneg_left hA2
          exact le_trans hSE_L hE1
  · rw [div_le_iff₀ hSA_V, div_mul_eq_mul_div, le_div_iff₀ hSA_L]
    calc (∑ i ∈ E, w i * V i) * (∑ i, w i * L i)
        ≤ (K * ∑ i ∈ E, w i * L i) * (∑ i, w i * L i) :=
          mul_le_mul_of_nonneg_right hE2 hSA_L.le
      _ ≤ (K * ∑ i ∈ E, w i * L i) * (∑ i, w i * V i) := by
          apply mul_le_mul_of_nonneg_left hA1
          exact mul_nonneg hK.le hSE_L

#print axioms v_sandwich
#print axioms ratio_le
#print axioms ratio_lt_371
#print axioms occupation_comparable

end CollatzConjecture.VSandwich
