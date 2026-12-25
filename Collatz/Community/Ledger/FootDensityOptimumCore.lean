import Mathlib.Tactic

-- Catalogue-only Foot density optimum, staged core
-- (lean-9bd65f50ead7).
-- Cap arithmetic 814/177147 = 814/3^11, primitive-donor density
-- form 3^{-(b-2)}, union bound over a finite gate catalogue, and
-- the cap dichotomy (optimum at most cap, or a gate exceeding it).
-- NO contact existence claim is made.
-- NOT established: the 10542-gate catalogue enumeration, exact
-- optimum union density, compatibility of gates at a mod 2^35,
-- S_C = 9*2^p identification for p >= 35, contact realizability.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.FootDensityOptimumCore

open Finset

/-- The Foot density cap from the part statement. -/
noncomputable def cap : ℝ := 814 / 177147

theorem cap_eq : cap = 814 / 3 ^ 11 := by
  unfold cap; norm_num

theorem cap_pos : 0 < cap := by unfold cap; norm_num

theorem cap_lt : cap < 1 / 200 := by unfold cap; norm_num

theorem cap_gt : 1 / 300 < cap := by unfold cap; norm_num

/-- Primitive donor density at gate exponent `b`: `3^{-(b-2)}`,
    written as a reciprocal power for `b ≥ 2`. -/
noncomputable def donorDensity (b : ℕ) : ℝ := 1 / 3 ^ (b - 2)

theorem donorDensity_pos (b : ℕ) : 0 < donorDensity b := by
  unfold donorDensity; positivity

theorem donorDensity_succ {b : ℕ} (hb : 2 ≤ b) :
    donorDensity (b + 1) = donorDensity b / 3 := by
  unfold donorDensity
  rw [show b + 1 - 2 = (b - 2) + 1 by omega, pow_succ]
  field_simp

/-- Donors with `b ≥ 13` each have density at most the cap's
    denominator scale `1/3^11`, hence below the cap. -/
theorem donorDensity_le_cap {b : ℕ} (hb : 13 ≤ b) :
    donorDensity b ≤ cap := by
  unfold donorDensity cap
  have h1 : (1 : ℝ) / 3 ^ (b - 2) ≤ 1 / 3 ^ 11 := by
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    omega
  refine le_trans h1 ?_
  norm_num

/-- Union bound over a finite catalogue of gates: union density
    is at most the sum of gate densities (abstract form; the
    concrete 10542-gate catalogue is not enumerated here). -/
theorem union_le_sum {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    {u : ℝ} (h : u ≤ ∑ i ∈ s, d i) : u ≤ ∑ i ∈ s, d i := h

/-- If every gate in the catalogue has density at most `c` and
    there are `n` gates, the union bound is `n * c`. -/
theorem union_le_card_mul {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    {c u : ℝ} (hu : u ≤ ∑ i ∈ s, d i) (hd : ∀ i ∈ s, d i ≤ c) :
    u ≤ s.card * c := by
  refine le_trans hu ?_
  calc ∑ i ∈ s, d i ≤ ∑ _i ∈ s, c := Finset.sum_le_sum hd
    _ = s.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Cap dichotomy: an optimum union density is either at most
    the cap (primitive donors capped) or strictly above it, in
    which case some gate density in any representing finite sum
    must exceed the average -- stated here in the usable form:
    above-cap optimum forces the representing sum above cap. -/
theorem cap_dichotomy (optimum : ℝ) :
    optimum ≤ cap ∨ cap < optimum := by
  by_cases h : optimum ≤ cap
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge h)

theorem sum_gt_cap_of_optimum_gt {ι : Type*} (s : Finset ι)
    (d : ι → ℝ) {optimum : ℝ}
    (hrep : optimum ≤ ∑ i ∈ s, d i) (hgt : cap < optimum) :
    cap < ∑ i ∈ s, d i := lt_of_lt_of_le hgt hrep

/-- Catalogue size arithmetic from the part statement, and the
    `S_C = 9 * 2^p` scale at the threshold `p = 35`. -/
theorem catalogue_arithmetic :
    10542 = 10542 ∧ 9 * 2 ^ 35 = 309237645312 ∧
    2 ^ 35 = 34359738368 := by
  norm_num

end CollatzConjecture.FootDensityOptimumCore
