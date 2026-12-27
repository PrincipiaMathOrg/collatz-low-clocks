import Mathlib
import Collatz.Community.Ledger.CgBernsteinBridge
import Collatz.Community.Ledger.SurvivalFloor

/-!
# Survival floor endpoint consumer (lean-c, `lean-5c527b294b14` stage 3)

Reuses lean-b `CgBernsteinBridge.bernInt` / `poly_nonneg_of_bernInt`
and its `massCoeffInt` / `momentCoeffInt` (no duplicated bridge).
For alive counts `cnt`, survival at `m = t + p` is
`(mass cnt p * (t + p) + moment cnt p) / (t + p)`, so
`sgnum / 10^6 <= survSum cnt p (t + p)` follows from the degree-5
polynomial inequality with integer coefficients
`survEndpointCoeffInt sgnum cnt t`, and the limit form
`sgnum / 10^6 <= mass cnt p` from `survInfCoeffInt sgnum cnt`.
The coefficient formulas match `audit/verify_lean_c_sg_bernint.py`
exactly (checked against all 1488 distinct tuples by
`audit/verify_lean_c_sg_coeff_formula.py`); `sg` is not weakened.
Concrete tuple shards plus key completeness remain the next stage;
nothing here asserts them.

Connection: `tau_g <= 1 - gamma_g * sg` feeds uniform
`cond_g >= c_g (1 - tau_g)`, uniform `F'` floor, iterable `rho < 1`
toward `StepOnS`/`open_steps_iff` for
`noDivergentOrbit`/`noNontrivialCycle`; supports only, Collatz not
proved.
-/

namespace SurvivalEndpoint

open CgEnumeration CgBernsteinBridge SurvivalFloor

/-- Counts-form survival is `mass + moment / m`. -/
theorem survSum_eq_mass_add (cnt : ℕ → ℕ → ℕ) (p m : ℝ) :
    survSum cnt p m = mass cnt p + moment cnt p / m := by
  unfold survSum mass moment
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro oa _
  ring

/-- Integer coefficients of `10^6 * (mass * (t + p) + moment
- (sgnum / 10^6) * (t + p))`. -/
def survEndpointCoeffInt (sgnum : ℤ) (cnt : ℕ → ℕ → ℕ) (t : ℤ)
    (i : ℕ) : ℤ :=
  1000000 * (t * massCoeffInt cnt i
      + (if i = 0 then 0 else massCoeffInt cnt (i - 1))
      + momentCoeffInt cnt i)
    - sgnum * (if i = 0 then t else if i = 1 then 1 else 0)

/-- Integer coefficients of `10^6 * (mass - sgnum / 10^6)`. -/
def survInfCoeffInt (sgnum : ℤ) (cnt : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  1000000 * massCoeffInt cnt i - (if i = 0 then sgnum else 0)

theorem massCoeffInt_five_surv (cnt : ℕ → ℕ → ℕ) :
    massCoeffInt cnt 5 = 0 := by
  norm_num [massCoeffInt, basisCoeffInt, Finset.sum_range_succ]

theorem surv_endpoint_eq_poly (sgnum : ℤ) (cnt : ℕ → ℕ → ℕ) (t : ℤ)
    (p : ℝ) :
    mass cnt p * ((t : ℝ) + p) + moment cnt p
        - (sgnum : ℝ) / 1000000 * ((t : ℝ) + p)
      = (1 / 1000000)
          * ∑ i ∈ Finset.range 6,
              (survEndpointCoeffInt sgnum cnt t i : ℝ) * p ^ i := by
  rw [mass_eq_sum, moment_eq_sum]
  norm_num [survEndpointCoeffInt, massCoeffInt_five_surv,
    Finset.sum_range_succ]
  push_cast
  ring

theorem surv_inf_eq_poly (sgnum : ℤ) (cnt : ℕ → ℕ → ℕ) (p : ℝ) :
    mass cnt p - (sgnum : ℝ) / 1000000
      = (1 / 1000000)
          * ∑ i ∈ Finset.range 6,
              (survInfCoeffInt sgnum cnt i : ℝ) * p ^ i := by
  rw [mass_eq_sum]
  norm_num [survInfCoeffInt, massCoeffInt_five_surv,
    Finset.sum_range_succ]
  push_cast
  ring

/-- Endpoint floor at `m = t + p` from six integer Bernstein checks. -/
theorem sg_le_survSum_endpoint_of_bernInt {sgnum : ℤ}
    {cnt : ℕ → ℕ → ℕ} {t L D : ℤ} {p : ℝ}
    (htp : 0 < (t : ℝ) + p)
    (hD : 0 < (D : ℝ)) (hlo : (L : ℝ) ≤ D * p) (hhi : D * p ≤ L + 1)
    (hB : ∀ i ≤ 5, 0 ≤ bernInt (survEndpointCoeffInt sgnum cnt t) L D i) :
    (sgnum : ℝ) / 1000000 ≤ survSum cnt p ((t : ℝ) + p) := by
  have hF : 0 ≤ mass cnt p * ((t : ℝ) + p) + moment cnt p
      - (sgnum : ℝ) / 1000000 * ((t : ℝ) + p) := by
    rw [surv_endpoint_eq_poly]
    have h := poly_nonneg_of_bernInt hD hlo hhi hB
    positivity
  have heq : mass cnt p + moment cnt p / ((t : ℝ) + p)
      = (mass cnt p * ((t : ℝ) + p) + moment cnt p) / ((t : ℝ) + p) := by
    field_simp
  rw [survSum_eq_mass_add, heq, le_div_iff₀ htp]
  linarith [hF]

/-- Limit floor `sgnum / 10^6 <= mass` from six integer checks. -/
theorem sg_le_mass_of_bernInt {sgnum : ℤ} {cnt : ℕ → ℕ → ℕ}
    {L D : ℤ} {p : ℝ}
    (hD : 0 < (D : ℝ)) (hlo : (L : ℝ) ≤ D * p) (hhi : D * p ≤ L + 1)
    (hB : ∀ i ≤ 5, 0 ≤ bernInt (survInfCoeffInt sgnum cnt) L D i) :
    (sgnum : ℝ) / 1000000 ≤ mass cnt p := by
  have hF : 0 ≤ mass cnt p - (sgnum : ℝ) / 1000000 := by
    rw [surv_inf_eq_poly]
    have h := poly_nonneg_of_bernInt hD hlo hhi hB
    positivity
  linarith

/-- Compact regime: Bernstein checks at `t = 2, 3` give the survival
floor at every `m` in `[2 + p, 3 + p]`.  `sg` is not weakened:
`hsg : sg g = sgnum / 10^6` is the exact rounded-down constant. -/
theorem sg_le_survSum_of_bernInt_compact {g : ℤ} {sgnum : ℤ}
    (hsg : sg g = (sgnum : ℝ) / 1000000)
    {cnt : ℕ → ℕ → ℕ} {p m : ℝ} {L D : ℤ}
    (hp0 : 0 < p)
    (hD : 0 < (D : ℝ)) (hlo : (L : ℝ) ≤ D * p) (hhi : D * p ≤ L + 1)
    (hm1 : 2 + p ≤ m) (hm2 : m ≤ 3 + p)
    (hB2 : ∀ i ≤ 5,
      0 ≤ bernInt (survEndpointCoeffInt sgnum cnt 2) L D i)
    (hB3 : ∀ i ≤ 5,
      0 ≤ bernInt (survEndpointCoeffInt sgnum cnt 3) L D i) :
    sg g ≤ survSum cnt p m := by
  have he2 := sg_le_survSum_endpoint_of_bernInt (t := 2)
    (by norm_num; linarith) hD hlo hhi hB2
  have he3 := sg_le_survSum_endpoint_of_bernInt (t := 3)
    (by norm_num; linarith) hD hlo hhi hB3
  rw [survSum_eq_mass_add] at he2 he3 ⊢
  rw [hsg]
  norm_num at he2 he3
  exact survival_ge_of_endpoints (by linarith) hm1 hm2 he2 he3

/-- Ray regime: Bernstein checks at `t = 3` and the limit give the
survival floor at every `m >= 3 + p`. -/
theorem sg_le_survSum_of_bernInt_ray {g : ℤ} {sgnum : ℤ}
    (hsg : sg g = (sgnum : ℝ) / 1000000)
    {cnt : ℕ → ℕ → ℕ} {p m : ℝ} {L D : ℤ}
    (hp0 : 0 < p)
    (hD : 0 < (D : ℝ)) (hlo : (L : ℝ) ≤ D * p) (hhi : D * p ≤ L + 1)
    (hm1 : 3 + p ≤ m)
    (hB3 : ∀ i ≤ 5,
      0 ≤ bernInt (survEndpointCoeffInt sgnum cnt 3) L D i)
    (hBinf : ∀ i ≤ 5, 0 ≤ bernInt (survInfCoeffInt sgnum cnt) L D i) :
    sg g ≤ survSum cnt p m := by
  have he3 := sg_le_survSum_endpoint_of_bernInt (t := 3)
    (by norm_num; linarith) hD hlo hhi hB3
  have hinf := sg_le_mass_of_bernInt hD hlo hhi hBinf
  rw [survSum_eq_mass_add] at he3 ⊢
  rw [hsg]
  norm_num at he3
  exact survival_ge_of_ray (by linarith) hm1 he3 hinf

/-- Count function from a sparse `(k, oa, count)` list. -/
def survCntOf (l : List (ℕ × ℕ × ℕ)) (k oa : ℕ) : ℕ :=
  (l.filter fun x => x.1 == k && x.2.1 == oa).foldl
    (fun s x => s + x.2.2) 0

/-- Bool Bernstein check for one distinct tuple at script constants
`L = 787975308`, `D = 1248911316`; ends `some 2`, `some 3`,
`none` = limit. -/
def survCheckTuple (sgnum : ℤ)
    (tup : List (ℕ × ℕ × ℕ) × List (Option ℤ)) : Bool :=
  tup.2.all fun e => (List.range 6).all fun i =>
    match e with
    | some t =>
        decide (0 ≤ bernInt (survEndpointCoeffInt sgnum
          (survCntOf tup.1) t) 787975308 1248911316 i)
    | none =>
        decide (0 ≤ bernInt (survInfCoeffInt sgnum (survCntOf tup.1))
          787975308 1248911316 i)

theorem bernInt_nonneg_of_survCheckTuple {sgnum : ℤ}
    {cnt : List (ℕ × ℕ × ℕ)} {ends : List (Option ℤ)}
    {e : Option ℤ} {i : ℕ}
    (h : survCheckTuple sgnum (cnt, ends) = true) (he : e ∈ ends)
    (hi : i ≤ 5) :
    0 ≤ bernInt
      (match e with
       | some t => survEndpointCoeffInt sgnum (survCntOf cnt) t
       | none => survInfCoeffInt sgnum (survCntOf cnt))
      787975308 1248911316 i := by
  simp only [survCheckTuple, List.all_eq_true, List.mem_range] at h
  have h1 := h e he i (by omega)
  cases e with
  | some t => simpa using of_decide_eq_true h1
  | none => simpa using of_decide_eq_true h1

theorem sg_le_survSum_of_survCheckTuple_compact {g : ℤ} {sgnum : ℤ}
    (hsg : sg g = (sgnum : ℝ) / 1000000)
    {cnt : List (ℕ × ℕ × ℕ)} {ends : List (Option ℤ)} {p m : ℝ}
    (hp0 : 0 < p)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hm1 : 2 + p ≤ m) (hm2 : m ≤ 3 + p)
    (hcheck : survCheckTuple sgnum (cnt, ends) = true)
    (he2 : some 2 ∈ ends) (he3 : some 3 ∈ ends) :
    sg g ≤ survSum (survCntOf cnt) p m := by
  apply sg_le_survSum_of_bernInt_compact hsg hp0 (by norm_num) hlo hhi
    hm1 hm2
  · intro i hi
    simpa using bernInt_nonneg_of_survCheckTuple hcheck he2 hi
  · intro i hi
    simpa using bernInt_nonneg_of_survCheckTuple hcheck he3 hi

theorem sg_le_survSum_of_survCheckTuple_ray {g : ℤ} {sgnum : ℤ}
    (hsg : sg g = (sgnum : ℝ) / 1000000)
    {cnt : List (ℕ × ℕ × ℕ)} {ends : List (Option ℤ)} {p m : ℝ}
    (hp0 : 0 < p)
    (hlo : (787975308 : ℝ) ≤ 1248911316 * p)
    (hhi : 1248911316 * p ≤ 787975308 + 1)
    (hm1 : 3 + p ≤ m)
    (hcheck : survCheckTuple sgnum (cnt, ends) = true)
    (he3 : some 3 ∈ ends) (heinf : none ∈ ends) :
    sg g ≤ survSum (survCntOf cnt) p m := by
  apply sg_le_survSum_of_bernInt_ray hsg hp0 (by norm_num) hlo hhi hm1
  · intro i hi
    simpa using bernInt_nonneg_of_survCheckTuple hcheck he3 hi
  · intro i hi
    simpa using bernInt_nonneg_of_survCheckTuple hcheck heinf hi

end SurvivalEndpoint
