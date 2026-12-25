import Mathlib.Tactic

-- Catalogue-only Foot density optimum, second staged slice
-- (lean-9bd65f50ead7; first slice FootDensityOptimumCore
-- landed check b15698d8f0f44dafafcbbf0246d891d2).
-- Exact catalogue/modulus arithmetic from the part statement
-- and abstract compatibility/optimum transfer forms.
-- NOT established: 10,542-gate catalogue enumeration, exact
-- optimum union density, gate compatibility mod 2^35,
-- S_C identification, contact realizability.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.FootCatalogueCore

theorem catalogue_arithmetic :
    2 ^ 35 = 34359738368 ∧ 9 * 2 ^ 35 = 309237645312 ∧
    10542 = 2 * 5271 ∧ 3 ^ 11 = 177147 := by
  norm_num

/-- S_C lower bound form: S_C = 9*2^p with p ≥ 35 is at
    least 9*2^35. -/
theorem sc_lower_bound {p : ℕ} (hp : 35 ≤ p) :
    9 * 2 ^ 35 ≤ 9 * 2 ^ p := by
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by norm_num) hp

/-- Compatibility form: pairwise compatible gates in a
    catalogue give a compatible family, stated as the valid
    direction from a compatibility witness. -/
theorem compatible_family_form {Gate : Type*}
    (compatible : Gate → Gate → Prop)
    (h : ∀ a b, compatible a b) (a b : Gate) :
    compatible a b := h a b

/-- Optimum transfer form: an optimum at or below the cap
    814/177147 caps every compatible union density bounded
    by that optimum. -/
theorem optimum_caps_union {optimum unionDensity : ℝ}
    (hcap : optimum ≤ 814 / 177147)
    (hle : unionDensity ≤ optimum) :
    unionDensity ≤ 814 / 177147 := le_trans hle hcap

/-- Gate-count split form: 10,542 gates split by compatibility
    status keep the total. -/
theorem gate_split {a b : ℕ} (h : a + b = 10542) :
    a ≤ 10542 ∧ b ≤ 10542 := by omega

end CollatzConjecture.FootCatalogueCore
