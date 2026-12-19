import Mathlib

/-! [lean-i] BACKUP do-not-submit until lean-13cac9d36a10 taken
properly. Sparse-H interval endpoints + odds non-collapsibility +
renewal-rate Jensen algebra (thinking-f delegate; audits
n-2b38d4a23f/n-f288730ba9/n-347b6cd633). Abstract algebra only;
persistence NOT established. -/

namespace SparseHEndpointsOddsRenewal

/-- Self-contained product monotonicity (avoids Mathlib signature
drift for `Finset.prod_le_prod`). -/
theorem prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, 0 ≤ f i :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i :=
      fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hfs hfgs)
      (Finset.prod_nonneg hfs)
      (le_trans (hf a (Finset.mem_insert_self a s))
        (hfg a (Finset.mem_insert_self a s)))

/-- Self-contained `∏ f ≤ 1` for factors in `[0,1]`. -/
theorem prod_le_one_of_mem {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  have h := prod_le_prod_of_nonneg s (fun i hi => (hf i hi).1)
    (fun i hi => (hf i hi).2)
  simpa using h

/-- Weierstrass corollary: cumulative hazard dominates endpoint
loss, `1 - ∏ (1 - h i) ≤ ∑ h i` for hazards in `[0,1]`. -/
theorem one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → ℝ)
    (hh : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ 1) :
    1 - ∏ i ∈ s, (1 - h i) ≤ ∑ i ∈ s, h i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hha := hh a (Finset.mem_insert_self a s)
    have hhs : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ 1 :=
      fun i hi => hh i (Finset.mem_insert_of_mem hi)
    have ih' := ih hhs
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - h i) :=
      Finset.prod_nonneg (fun i hi => by linarith [(hhs i hi).2])
    have hP1 : ∏ i ∈ s, (1 - h i) ≤ 1 :=
      prod_le_one_of_mem s
        (fun i hi => ⟨by linarith [(hhs i hi).2],
          by linarith [(hhs i hi).1]⟩)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith [ih', hP0, hP1, hha.1, hha.2,
      mul_le_mul_of_nonneg_left hP1 hha.1]

/-- Lower endpoint attainment: a single hazard `1 - S` has survival
`S` and cumulative hazard exactly `1 - S`. -/
theorem single_hazard_endpoint (S : ℝ) :
    1 - (1 - S) = S ∧ (1 - S) = 1 - S := ⟨by ring, rfl⟩

/-- Upper endpoint attainment: equal hazards `1 - c` over `n` steps
with `c ^ n = S` have survival `S` and cumulative hazard `n (1 - c)`.
No rpow needed; `c` is a hypothesis. -/
theorem equal_hazard_endpoint (n : ℕ) (c S : ℝ) (hc : c ^ n = S) :
    (∏ _i : Fin n, (1 - (1 - c))) = S ∧
      (∑ _i : Fin n, (1 - c)) = n * (1 - c) := by
  constructor
  · simp only [sub_sub_cancel]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hc
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Odds non-collapsibility, exact rational counterexample: each
stratum has odds ratio exactly `2`, while the marginal odds ratio
`98 / 57` is strictly below `2`. -/
theorem odds_counterexample :
    ((2 / 11 : ℝ) / (9 / 11)) / ((1 / 10 : ℝ) / (9 / 10)) = 2 ∧
    ((2 / 3 : ℝ) / (1 / 3)) / ((1 / 2 : ℝ) / (1 / 2)) = 2 ∧
    (98 / 57 : ℝ) < 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Renewal-rate Jensen/Cauchy algebra: for weights `w ≥ 0` summing
to `1` and positive durations `T`,
`(∑ w i * T i) * (∑ w i / T i) ≥ 1`. -/
theorem renewal_rate_ge_one {ι : Type*} (s : Finset ι)
    (w T : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hT : ∀ i ∈ s, 0 < T i) (hsum : ∑ i ∈ s, w i = 1) :
    1 ≤ (∑ i ∈ s, w i * T i) * (∑ i ∈ s, w i / T i) := by
  set a : ι → ℝ := fun i => Real.sqrt (w i * T i) with ha
  set b : ι → ℝ := fun i => Real.sqrt (w i / T i) with hb
  have hab : ∀ i ∈ s, a i * b i = w i := by
    intro i hi
    have hwi := hw i hi
    have hTi := hT i hi
    have hprod : (w i * T i) * (w i / T i) = w i ^ 2 := by
      first
        | (field_simp; ring)
        | field_simp
        | (rw [mul_div_assoc, mul_comm (w i * T i) (w i), ← mul_div_assoc,
            mul_div_cancel_left₀ _ hTi.ne']; ring)
    calc a i * b i = Real.sqrt ((w i * T i) * (w i / T i)) := by
          rw [ha, hb, ← Real.sqrt_mul (mul_nonneg hwi hTi.le)]
      _ = w i := by rw [hprod, Real.sqrt_sq hwi]
  have ha2 : ∀ i ∈ s, a i ^ 2 = w i * T i := by
    intro i hi
    rw [ha]
    exact Real.sq_sqrt (mul_nonneg (hw i hi) (hT i hi).le)
  have hb2 : ∀ i ∈ s, b i ^ 2 = w i / T i := by
    intro i hi
    rw [hb]
    exact Real.sq_sqrt (div_nonneg (hw i hi) (hT i hi).le)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  rw [Finset.sum_congr rfl hab, hsum] at hcs
  rw [Finset.sum_congr rfl ha2, Finset.sum_congr rfl hb2] at hcs
  nlinarith [hcs]

/-- Exponential survival upper bound: `∏ (1 - h i) ≤ exp (-∑ h i)`
for hazards in `[0,1]`, from `1 - x ≤ exp (-x)` factorwise. -/
theorem prod_le_exp_neg_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → ℝ)
    (hh : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ 1) :
    ∏ i ∈ s, (1 - h i) ≤ Real.exp (-∑ i ∈ s, h i) := by
  have hfactor : ∀ i ∈ s, 1 - h i ≤ Real.exp (-h i) := by
    intro i _hi
    have h1 := Real.add_one_le_exp (-h i)
    linarith
  have hprod : ∏ i ∈ s, (1 - h i) ≤ ∏ i ∈ s, Real.exp (-h i) :=
    prod_le_prod_of_nonneg s
      (fun i hi => by linarith [(hh i hi).2]) hfactor
  refine le_trans hprod ?_
  first
    | (rw [← Real.exp_sum]; congr 1; rw [Finset.sum_neg_distrib])
    | (have hsum := Real.exp_sum s (fun i => -h i)
       rw [Finset.sum_neg_distrib] at hsum
       exact le_of_eq hsum.symm)
    | (rw [← Real.exp_sum, Finset.sum_neg_distrib])

end SparseHEndpointsOddsRenewal
