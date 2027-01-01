import Mathlib

set_option maxHeartbeats 1000000

namespace CollatzConjecture.ExtensionRatioAlgebra

/-!
# Extension-ratio coefficient algebra (identical / iterate / u-scaling)

Formalizes the coefficient algebra stipulated in notes `n-e1dc76d643`,
`n-5dad7c89cc`, `n-084385a5ae` and `n-e2bb5270d1` (stage of part
`lean-6a948979901c`), under stipulated definitions only:

- `sOf t o = o * log 3 - t * log 2` is the height `s` of a prefix of length
  `t` with odd count `o`.
- `coeff h τ V t o` is the merged-orbit extension ratio
  `a(t,o) = [2^{-t h} e^{τ s} V(s)] / [2^{-h} e^{τ log(3/2)} V(log(3/2))]`
  from `n-e2bb5270d1` §2, written with `exp (-t * h * log 2)` in place of
  the real power `2^{-t h}`; `powTwo_eq_rpow` proves the two forms agree.
  Here `h` and `τ` are the stipulated killed-walk constants and `V` the
  stipulated harmonic function. No analytic property of `V` (existence,
  `V = O(1+s)`, positivity on the whole range, the BAL local limit) is
  proved here; positivity is taken as an explicit hypothesis where used.

Proved: `coeff_one_one` (the coefficient at `(1,1)` is `1`),
`coeff_pos`, the delay-step (`u`-scaling) ratio `coeff_succ_t_ratio` and
odd-step ratio `coeff_succ_o_ratio`, telescoping product chains
(`prod_range_div_telescope`, `prod_coeff_chain`), and the sign lemmas
`iterate_term_nonneg`, `coeff_sum_nonneg`, `merged_sum_nonneg`,
`assembly_ge_of_generic_nonneg` behind the `S2`/assembly signs
(`G_H ≥ 0`, merged-orbit sums nonnegative).

Not proved here (named unproved links): the BAL killed-walk local limit
itself, existence/closed form and growth of `V`, the polynomial
first-merge bound for u-scaling tails, generic distinct-slope overlaps,
constancy of `F` or phase cancellation, the `S` constant and `StepOnS`.
Both row-314 callbacks (`noNontrivialCycle`, `noDivergentOrbit`) and
`ChartAsk` remain open.
-/

/-- Height `s = o log 3 - t log 2` of a length-`t` prefix with `o` odd steps. -/
noncomputable def sOf (t o : ℕ) : ℝ := (o : ℝ) * Real.log 3 - (t : ℝ) * Real.log 2

theorem sOf_one_one : sOf 1 1 = Real.log (3 / 2) := by
  simp only [sOf, Nat.cast_one, one_mul]
  rw [← Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]

theorem sOf_succ_t (t o : ℕ) : sOf (t + 1) o = sOf t o - Real.log 2 := by
  simp only [sOf]
  push_cast
  ring

theorem sOf_succ_o (t o : ℕ) : sOf t (o + 1) = sOf t o + Real.log 3 := by
  simp only [sOf]
  push_cast
  ring

/-- The exponential form of `2^x` used in `coeff`: `exp (x * log 2) = 2^x`. -/
theorem powTwo_eq_rpow (x : ℝ) : Real.exp (x * Real.log 2) = (2 : ℝ) ^ x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- The merged-orbit extension ratio `a(t,o)` under the stipulated
definitions: `[2^{-t h} e^{τ s} V(s)] / [2^{-h} e^{τ log(3/2)} V(log(3/2))]`
with `s = sOf t o`, the powers of two written in exponential form. -/
noncomputable def coeff (h τ : ℝ) (V : ℝ → ℝ) (t o : ℕ) : ℝ :=
  (Real.exp (-(t : ℝ) * h * Real.log 2) * Real.exp (τ * sOf t o) * V (sOf t o)) /
  (Real.exp (-h * Real.log 2) * Real.exp (τ * Real.log (3 / 2)) * V (Real.log (3 / 2)))

/-- `coeff` agrees with the `2^{-t h}` real-power form stated in the notes. -/
theorem coeff_eq_note_form {h τ : ℝ} {V : ℝ → ℝ} {t o : ℕ} :
    coeff h τ V t o =
      ((2 : ℝ) ^ (-(t : ℝ) * h) * Real.exp (τ * sOf t o) * V (sOf t o)) /
      ((2 : ℝ) ^ (-h) * Real.exp (τ * Real.log (3 / 2)) * V (Real.log (3 / 2))) := by
  unfold coeff
  rw [powTwo_eq_rpow (-(t : ℝ) * h), powTwo_eq_rpow (-h)]

/-- The coefficient at the identity prefix `(1,1)`, whose height is
`log (3/2)`, is `1`. -/
theorem coeff_one_one {h τ : ℝ} {V : ℝ → ℝ} (hV : V (Real.log (3 / 2)) ≠ 0) :
    coeff h τ V 1 1 = 1 := by
  have hden : Real.exp (-h * Real.log 2) * Real.exp (τ * Real.log (3 / 2)) *
      V (Real.log (3 / 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)) hV
  unfold coeff
  rw [sOf_one_one]
  have e1 : (-((1 : ℕ) : ℝ) * h * Real.log 2) = (-h * Real.log 2) := by push_cast; ring
  rw [e1]
  exact div_self hden

/-- Positivity of the coefficient from positivity of `V` at the two heights. -/
theorem coeff_pos {h τ : ℝ} {V : ℝ → ℝ} {t o : ℕ}
    (h1 : 0 < V (sOf t o)) (h0 : 0 < V (Real.log (3 / 2))) :
    0 < coeff h τ V t o := by
  unfold coeff
  exact div_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) h1)
    (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) h0)

/-- Delay-step (`u`-scaling) ratio: passing from length `t` to length `t+1`
at the same odd count `o` multiplies the coefficient by
`exp (-h log 2 - τ log 2) * (V(s - log 2) / V(s))`. -/
theorem coeff_succ_t_ratio {h τ : ℝ} {V : ℝ → ℝ} {t o : ℕ}
    (hVs : V (sOf t o) ≠ 0) (hV0 : V (Real.log (3 / 2)) ≠ 0) :
    coeff h τ V (t + 1) o / coeff h τ V t o =
      Real.exp (-h * Real.log 2 - τ * Real.log 2) * (V (sOf (t + 1) o) / V (sOf t o)) := by
  have hexp1 : Real.exp (-h * Real.log 2) ≠ 0 := Real.exp_ne_zero _
  have hexp2 : Real.exp (τ * Real.log (3 / 2)) ≠ 0 := Real.exp_ne_zero _
  have e1 : (-((t + 1 : ℕ) : ℝ) * h * Real.log 2) =
      (-(t : ℝ) * h * Real.log 2) + (-h * Real.log 2) := by push_cast; ring
  have e2 : (τ * sOf (t + 1) o) = (τ * sOf t o) + (-(τ * Real.log 2)) := by
    rw [sOf_succ_t]; ring
  have e3 : (-h * Real.log 2 - τ * Real.log 2) =
      (-h * Real.log 2) + (-(τ * Real.log 2)) := by ring
  unfold coeff
  rw [e1, e2, Real.exp_add, Real.exp_add, e3, Real.exp_add]
  field_simp [hVs, hV0, hexp1, hexp2]

/-- Odd-step ratio: passing from odd count `o` to `o+1` at the same length
`t` multiplies the coefficient by `exp (τ log 3) * (V(s + log 3) / V(s))`. -/
theorem coeff_succ_o_ratio {h τ : ℝ} {V : ℝ → ℝ} {t o : ℕ}
    (hVs : V (sOf t o) ≠ 0) (hV0 : V (Real.log (3 / 2)) ≠ 0) :
    coeff h τ V t (o + 1) / coeff h τ V t o =
      Real.exp (τ * Real.log 3) * (V (sOf t (o + 1)) / V (sOf t o)) := by
  have hexp1 : Real.exp (-h * Real.log 2) ≠ 0 := Real.exp_ne_zero _
  have hexp2 : Real.exp (τ * Real.log (3 / 2)) ≠ 0 := Real.exp_ne_zero _
  have e2 : (τ * sOf t (o + 1)) = (τ * sOf t o) + (τ * Real.log 3) := by
    rw [sOf_succ_o]; ring
  unfold coeff
  rw [e2, Real.exp_add]
  field_simp [hVs, hV0, hexp1, hexp2]

/-- Telescoping product of successive ratios over a chain. -/
theorem prod_range_div_telescope (Φ : ℕ → ℝ) (n : ℕ) (hΦ : ∀ i, i ≤ n → Φ i ≠ 0) :
    ∏ i ∈ Finset.range n, (Φ (i + 1) / Φ i) = Φ n / Φ 0 := by
  have aux : ∀ n, (∀ i, i ≤ n → Φ i ≠ 0) →
      ∏ i ∈ Finset.range n, (Φ (i + 1) / Φ i) = Φ n / Φ 0 := by
    intro n
    induction n with
    | zero =>
      intro hΦ
      simp [div_self (hΦ 0 le_rfl)]
    | succ n ih =>
      intro hΦ
      have hΦ' : ∀ i, i ≤ n → Φ i ≠ 0 := fun i hi => hΦ i (le_trans hi (Nat.le_succ n))
      rw [Finset.prod_range_succ, ih hΦ']
      field_simp [hΦ 0 (Nat.zero_le (n + 1)), hΦ n (Nat.le_succ n)]
  exact aux n hΦ

/-- Product chain for extension ratios along a delay chain at fixed odd
count `o`: the product of the successive ratios is the endpoint ratio. -/
theorem prod_coeff_chain {h τ : ℝ} {V : ℝ → ℝ} {t o n : ℕ}
    (hne : ∀ i, i ≤ n → coeff h τ V (t + i) o ≠ 0) :
    ∏ i ∈ Finset.range n, (coeff h τ V (t + i + 1) o / coeff h τ V (t + i) o) =
      coeff h τ V (t + n) o / coeff h τ V t o := by
  have ht := prod_range_div_telescope (fun i => coeff h τ V (t + i) o) n hne
  have hidx : ∀ i : ℕ, t + (i + 1) = t + i + 1 := fun i => by omega
  simp only [hidx, Nat.add_zero] at ht
  exact ht

/-- Sign of one aggregate iterate term `c_s 2^{-s h} F(x)/F(y)` in `A_H`
(`n-084385a5ae` Theorem 2): nonnegative weights and `F ≥ 0` give a
nonnegative term. -/
theorem iterate_term_nonneg {h c x y : ℝ} {F : ℝ → ℝ} (hc : 0 ≤ c) (s : ℕ)
    (hFx : 0 ≤ F x) (hFy : 0 < F y) :
    0 ≤ c * Real.exp (-(s : ℝ) * h * Real.log 2) * (F x / F y) :=
  mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (div_nonneg hFx hFy.le)

/-- A finite assembly sum `∑ c_i a(t_i, o_i)` with nonnegative weights and
positive `V` values is nonnegative (merged-orbit / generic assembly sign). -/
theorem coeff_sum_nonneg {ι : Type*} {h τ : ℝ} {V : ℝ → ℝ}
    (s : Finset ι) (c : ι → ℝ) (tt oo : ι → ℕ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hV : ∀ i ∈ s, 0 < V (sOf (tt i) (oo i)))
    (hV0 : 0 < V (Real.log (3 / 2))) :
    0 ≤ ∑ i ∈ s, c i * coeff h τ V (tt i) (oo i) :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (coeff_pos (hV i hi) hV0).le

/-- The merged-orbit sum `∑ F_{t,o} a(t,o)` with natural-number
multiplicities `F` is nonnegative. -/
theorem merged_sum_nonneg {ι : Type*} {h τ : ℝ} {V : ℝ → ℝ}
    (s : Finset ι) (F : ι → ℕ) (tt oo : ι → ℕ)
    (hV : ∀ i ∈ s, 0 < V (sOf (tt i) (oo i)))
    (hV0 : 0 < V (Real.log (3 / 2))) :
    0 ≤ ∑ i ∈ s, (F i : ℝ) * coeff h τ V (tt i) (oo i) :=
  coeff_sum_nonneg s (fun i => (F i : ℝ)) tt oo (fun i _ => Nat.cast_nonneg _) hV hV0

/-- Assembly sign: adding a nonnegative generic-slope contribution `G`
(`G_H ≥ 0` in `n-e2bb5270d1` §3) can only increase the assembled total. -/
theorem assembly_ge_of_generic_nonneg {M A G : ℝ} (hG : 0 ≤ G) : M + A ≤ M + A + G := by
  linarith

#print axioms coeff_one_one
#print axioms coeff_pos
#print axioms coeff_succ_t_ratio
#print axioms coeff_succ_o_ratio
#print axioms prod_coeff_chain
#print axioms coeff_sum_nonneg
#print axioms merged_sum_nonneg

end CollatzConjecture.ExtensionRatioAlgebra
