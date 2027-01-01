import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

/-!
# Affine-pair Lyapunov drift and pointwise priced dichotomy (conditional)

Source part lean-c87b29c27430 / notes n-edb2f00419, n-e7309d8222 are
stubs: no source defines companion A, Shield A, margin, or the
density-one exponent `0.8242`.  This file formalizes only what is
provable without inventing definitions:

* `rho = (1+√3)/(2√2)`, the fair-parity mean square-root factor,
  with `rho^2 = (2+√3)/4 < 15/16` and `rho < 1`;
* geometric decay from a `rho^t` bound (conditional analytic core);
* the pointwise priced-iff-Shield dichotomy as a schema with all
  part-specific notions as explicit hypotheses.

Caution recorded from exact computation: mean sqrt drift plus Markov
supports a density-one exponent only above `1 + 2*log2(rho) ≈ 0.89997`,
not `0.8242`; the latter would need a large-deviation/log-drift input
and is therefore not asserted here.  Density-one truncation and any
Mazur restart barrier remain unformalized inputs, and no pointwise
Collatz conclusion is claimed.
-/


namespace CollatzConjecture.AffinePairLyapunovDichotomy

/-- Mean square-root drift factor for the affine-pair Lyapunov function. -/
noncomputable def rho : ℝ := (1 + Real.sqrt 3) / (2 * Real.sqrt 2)

theorem rho_pos : 0 < rho := by
  unfold rho
  positivity

theorem rho_sq : rho ^ 2 = (2 + Real.sqrt 3) / 4 := by
  unfold rho
  rw [div_pow, add_pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem rho_sq_lt : rho ^ 2 < 15 / 16 := by
  rw [rho_sq]
  have h : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 7 / 4)]
    norm_num
  linarith

theorem rho_lt_one : rho < 1 := by
  have h := rho_sq_lt
  nlinarith [rho_pos, sq_nonneg (rho - 1)]

/-- One-shot geometric decay from the mean drift factor: any quantity
bounded by `rho ^ t * x` with `x ≥ 0` is eventually below any positive
threshold.  This is the conditional analytic core; a density-one
statement for actual Collatz orbits would enter as an explicit
hypothesis supplying such a bound, and is not asserted here. -/
theorem eventually_rho_pow_mul_lt {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, rho ^ t * x < ε := by
  have htend : Filter.Tendsto (fun t : ℕ => rho ^ t * x) Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt_one
    simpa using h.mul_const x
  have hmem : ∀ᶠ t : ℕ in Filter.atTop, rho ^ t * x < ε :=
    htend.eventually (Iio_mem_nhds hε)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hmem
  exact ⟨T, hT⟩

/-- `rho` is the fair-parity mean square-root factor:
`(√(1/2) + √(3/2)) / 2`. -/
theorem rho_eq_mean_sqrt_factor :
    rho = (Real.sqrt (1 / 2) + Real.sqrt (3 / 2)) / 2 := by
  unfold rho
  rw [show Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one],
      show Real.sqrt (3 / 2 : ℝ) = Real.sqrt 3 / Real.sqrt 2 by
        rw [Real.sqrt_div (by norm_num)]]
  field_simp

/-- Pointwise priced dichotomy schema.  The priced-iff-Shield
characterisation and the descent/catalogue alternative for non-Shield
contacts are explicit hypotheses (outside inputs); the conclusion is
the exact pointwise alternative, with no density exception. -/
theorem priced_or_descent {Priced Shield Descent : ℕ → Prop}
    (priced_iff_shield : ∀ v, Priced v ↔ Shield v)
    (descent_of_not_shield : ∀ v, ¬ Shield v → Descent v)
    (v : ℕ) : Priced v ∨ Descent v := by
  by_cases h : Shield v
  · exact Or.inl ((priced_iff_shield v).mpr h)
  · exact Or.inr (descent_of_not_shield v h)

/-- Margin form of the dichotomy: contacts for all `v`, Shield
characterised by margin at least `2^26`, priced iff Shield, else
descent or catalogue.  All part-specific notions are explicit
hypotheses; no source note defines companion A / Shield A, so they are
not identified with landed catalogue predicates here. -/
theorem priced_or_descent_or_catalogue
    {Contact Priced ShieldA Descent Catalogue : ℕ → Prop}
    {margin : ℕ → ℕ}
    (hcontact : ∀ v, Contact v)
    (hmargin : ∀ v, Contact v → (ShieldA v ↔ 2 ^ 26 ≤ margin v))
    (hpriced : ∀ v, Contact v → (Priced v ↔ ShieldA v))
    (hfallback : ∀ v, Contact v → ¬ ShieldA v → Descent v ∨ Catalogue v) :
    ∀ v, Priced v ∨ Descent v ∨ Catalogue v := by
  intro v
  by_cases h : ShieldA v
  · exact Or.inl ((hpriced v (hcontact v)).mpr h)
  · exact (hfallback v (hcontact v) h).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)

end CollatzConjecture.AffinePairLyapunovDichotomy
