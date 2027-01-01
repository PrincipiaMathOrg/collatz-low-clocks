import Mathlib

/-!
# Theorem R (agg-ratio §3.3; CONFIRMED by critic-108 item 4): a ratio-native AGG-η criterion

Abstract real inequalities. Write `a = e^{(s)}_t`, `b = e^{(s+1)}_t`, `a' = e^{(s)}_{t+1}`
(all positive), `CS = √(a b)` and `x = a' − ½(a + b)`.

* (V) `a' ≤ (1+η₁) a` and (G) `a ≤ (1+η₂)² b` give `a' ≤ (1+η₁)(1+η₂) √(a b)`  (`gm_bound`);
* with `(1+η₁)(1+η₂) ≤ 1+η` this yields `x ≤ η · CS`, i.e. AGG-η (`theoremR`, `theoremR'`),
  by AM–GM `√(ab) ≤ ½(a+b)`; no lower bound on CS is used;
* the log (supermartingale) reading `log a' ≤ ½ log a + ½ log b + log (1+η)` (`theoremR_log`);
* the exact ratio formula `x / CS = e^{−v−ℓ/2} − cosh(ℓ/2)` (§3.2, `ratio_formula`) and its
  one-sided consequence (`x_le_of_vl`).
-/

namespace CollatzConjecture.AggRatioCriterion

open Real

/-- `a ≤ (1+η₂)² b` gives `a ≤ (1+η₂) √(a b)`. -/
theorem le_mul_sqrt {a b η₂ : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (h2 : 0 ≤ 1 + η₂)
    (hG : a ≤ (1 + η₂) ^ 2 * b) : a ≤ (1 + η₂) * √(a * b) := by
  have hs : √a ≤ (1 + η₂) * √b := by
    calc √a ≤ √((1 + η₂) ^ 2 * b) := Real.sqrt_le_sqrt hG
      _ = (1 + η₂) * √b := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
  calc a = √a * √a := (Real.mul_self_sqrt ha).symm
    _ ≤ √a * ((1 + η₂) * √b) := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg a)
    _ = (1 + η₂) * √(a * b) := by rw [Real.sqrt_mul ha]; ring

/-- **Theorem R, GM form.** (V) and (G) give `a' ≤ (1+η₁)(1+η₂) √(a b)`. -/
theorem gm_bound {a b a' η₁ η₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (h2 : 0 ≤ 1 + η₂) (hV : a' ≤ (1 + η₁) * a) (hG : a ≤ (1 + η₂) ^ 2 * b) :
    a' ≤ (1 + η₁) * (1 + η₂) * √(a * b) := by
  have h1 : 0 ≤ 1 + η₁ := by
    by_contra h
    push Not at h
    nlinarith
  calc a' ≤ (1 + η₁) * a := hV
    _ ≤ (1 + η₁) * ((1 + η₂) * √(a * b)) :=
        mul_le_mul_of_nonneg_left (le_mul_sqrt ha.le hb.le h2 hG) h1
    _ = (1 + η₁) * (1 + η₂) * √(a * b) := by ring

/-- AM–GM: `√(a b) ≤ ½(a + b)`. -/
theorem sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ (a + b) / 2 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hs := Real.sq_sqrt hab
  have hn := Real.sqrt_nonneg (a * b)
  nlinarith [sq_nonneg (√(a * b) - (a + b) / 2), sq_nonneg (a - b)]

/-- `a' ≤ (1+η) √(a b)` (the intermediate GM bound of Theorem R). -/
theorem gm_bound_eta {a b a' η₁ η₂ η : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (h2 : 0 ≤ 1 + η₂) (hη : (1 + η₁) * (1 + η₂) ≤ 1 + η)
    (hV : a' ≤ (1 + η₁) * a) (hG : a ≤ (1 + η₂) ^ 2 * b) :
    a' ≤ (1 + η) * √(a * b) :=
  (gm_bound ha hb ha' h2 hV hG).trans
    (mul_le_mul_of_nonneg_right hη (Real.sqrt_nonneg _))

/-- **Theorem R (AGG-η).** Under (V), (G) and `(1+η₁)(1+η₂) ≤ 1+η`,
`x = a' − ½(a+b) ≤ η · √(a b)`. -/
theorem theoremR {a b a' η₁ η₂ η : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (h2 : 0 ≤ 1 + η₂) (hη : (1 + η₁) * (1 + η₂) ≤ 1 + η)
    (hV : a' ≤ (1 + η₁) * a) (hG : a ≤ (1 + η₂) ^ 2 * b) :
    a' - (a + b) / 2 ≤ η * √(a * b) := by
  have h := gm_bound_eta ha hb ha' h2 hη hV hG
  have h' := sqrt_mul_le_half_add ha.le hb.le
  nlinarith

/-- Theorem R in the note's form `e^{(s)}_{t+1} ≤ ½(a+b) + η·CS`. -/
theorem theoremR' {a b a' η₁ η₂ η : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (h2 : 0 ≤ 1 + η₂) (hη : (1 + η₁) * (1 + η₂) ≤ 1 + η)
    (hV : a' ≤ (1 + η₁) * a) (hG : a ≤ (1 + η₂) ^ 2 * b) :
    a' ≤ (a + b) / 2 + η * √(a * b) := by
  have := theoremR ha hb ha' h2 hη hV hG
  linarith

/-- The constant of the note: `(1+η₁)(1+η₂) ≤ 1.061` gives `x ≤ 0.061 · CS`. -/
theorem theoremR_061 {a b a' η₁ η₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (h2 : 0 ≤ 1 + η₂) (hη : (1 + η₁) * (1 + η₂) ≤ 1.061)
    (hV : a' ≤ (1 + η₁) * a) (hG : a ≤ (1 + η₂) ^ 2 * b) :
    a' - (a + b) / 2 ≤ 0.061 * √(a * b) :=
  theoremR ha hb ha' h2 (by norm_num at hη ⊢; linarith) hV hG

/-- The data case η₁ = η₂ = 0 ((M_t) and (M_s)) gives Lemma AGG: `x ≤ 0`. -/
theorem lemmaAGG_of_mono {a b a' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hMt : a' ≤ a) (hMs : a ≤ b) : a' - (a + b) / 2 ≤ 0 := by
  have := theoremR (η₁ := 0) (η₂ := 0) (η := 0) ha hb ha' (by norm_num) (by norm_num)
    (by simpa using hMt) (by simpa using hMs)
  simpa using this

/-- Supermartingale reading: `log a' ≤ ½ log a + ½ log b + log (1+η)`. -/
theorem theoremR_log {a b a' η₁ η₂ η : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (h2 : 0 ≤ 1 + η₂) (hη : (1 + η₁) * (1 + η₂) ≤ 1 + η)
    (hV : a' ≤ (1 + η₁) * a) (hG : a ≤ (1 + η₂) ^ 2 * b) :
    Real.log a' ≤ Real.log a / 2 + Real.log b / 2 + Real.log (1 + η) := by
  have h := gm_bound_eta ha hb ha' h2 hη hV hG
  have hab : 0 < a * b := mul_pos ha hb
  have hs : 0 < √(a * b) := Real.sqrt_pos.mpr hab
  have h1 : 0 < 1 + η := by
    by_contra hc
    push Not at hc
    nlinarith
  have := Real.log_le_log ha' h
  rw [Real.log_mul h1.ne' hs.ne', Real.log_sqrt hab.le, Real.log_mul ha.ne' hb.ne'] at this
  linarith

/-- **Ratio formula (§3.2).** With `a' = a e^{−v}` and `b = a e^{ℓ}`,
`(a' − ½(a+b)) / √(a b) = e^{−v−ℓ/2} − cosh(ℓ/2)`. -/
theorem ratio_formula {a v ℓ : ℝ} (ha : 0 < a) :
    (a * exp (-v) - (a + a * exp ℓ) / 2) / √(a * (a * exp ℓ)) =
      exp (-v - ℓ / 2) - cosh (ℓ / 2) := by
  have hcs : √(a * (a * exp ℓ)) = a * exp (ℓ / 2) := by
    rw [show a * (a * exp ℓ) = (a * exp (ℓ / 2)) ^ 2 by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf]
    exact Real.sqrt_sq (by positivity)
  have h1 : exp ℓ = exp (ℓ / 2) * exp (ℓ / 2) := by rw [← Real.exp_add]; ring_nf
  have h2 : exp (-v - ℓ / 2) = exp (-v) / exp (ℓ / 2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (ℓ / 2), ← div_eq_mul_inv]
  rw [hcs, Real.cosh_eq, h2, Real.exp_neg (ℓ / 2), h1]
  have he : exp (ℓ / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

/-- One-sided consequence: `v + ℓ/2 ≥ −log(1+η)` gives `x ≤ η · CS` (uses `cosh ≥ 1`). -/
theorem x_le_of_vl {a v ℓ η : ℝ} (ha : 0 < a) (hη : 0 < 1 + η)
    (hvl : -Real.log (1 + η) ≤ v + ℓ / 2) :
    a * exp (-v) - (a + a * exp ℓ) / 2 ≤ η * √(a * (a * exp ℓ)) := by
  have hcs : 0 < √(a * (a * exp ℓ)) := Real.sqrt_pos.mpr (by positivity)
  have hr := ratio_formula (v := v) (ℓ := ℓ) ha
  have he : exp (-v - ℓ / 2) ≤ 1 + η := by
    calc exp (-v - ℓ / 2) ≤ exp (Real.log (1 + η)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 + η := Real.exp_log hη
  have hc : 1 ≤ cosh (ℓ / 2) := Real.one_le_cosh _
  rw [div_eq_iff hcs.ne'] at hr
  rw [hr]
  nlinarith

end CollatzConjecture.AggRatioCriterion

#print axioms CollatzConjecture.AggRatioCriterion.theoremR
#print axioms CollatzConjecture.AggRatioCriterion.theoremR'
#print axioms CollatzConjecture.AggRatioCriterion.theoremR_061
#print axioms CollatzConjecture.AggRatioCriterion.theoremR_log
#print axioms CollatzConjecture.AggRatioCriterion.lemmaAGG_of_mono
#print axioms CollatzConjecture.AggRatioCriterion.ratio_formula
#print axioms CollatzConjecture.AggRatioCriterion.x_le_of_vl
