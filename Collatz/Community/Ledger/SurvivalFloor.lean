import Mathlib
import Collatz.Community.Ledger.CgEnumeration
import Collatz.Community.Ledger.TauReduction

/-!
# Good-key survival floor stage (lean-c, `lean-5c527b294b14` stage 2,
note `n-1c3801d2b9` sec. 3)

Survival of a good key is `∑ alive basis p k * (1 + (oa - 4p) / m)`
(`alpha = basis p k`, `k = oa + min(g4,0) - min(g,0)`, landed
`CgEnumeration.alpha_eq_basis`), affine in `1 / m`.  This file lands
the counts form `survSum_eq_affine` and the endpoint reduction
`survival_ge_of_endpoints` / `survival_ge_of_ray` (via landed
`TauReduction.affine_inv_min_interval/ray`): a floor `s` at the
realizable endpoints `m = 2 + p, 3 + p` (resp. `3 + p, ∞`) gives
survival `≥ s` at every realizable `m`.

Exact scan (audit/verify_lean_c_sg_exact.py, integer Bernstein on
`p ∈ [15601/24727, 31867/50508]`, all keys, distinct count tuples
484/476/404/124 for g = -2, -1, 0, 1): floors
`sg = 629913/565169/496473/615557` (×10⁻⁶) ALL PASS, worst Bernstein
coefficient `3.58e-7` (`g = 0`).  Note the true minima are
`0.62991368` (`g = -2`) and `0.56516979` (`g = -1`): the 6dp values
in `n-1c3801d2b9` round up there, so `sg` here is rounded down.
Concrete Lean discharge of the endpoint inequalities for the distinct
tuples plus key completeness is the remaining stage, as with
`CgEnumeration`; no floor is asserted in Lean without its endpoint
inputs.

Connection: `tau_g ≤ 1 - gamma_g * sg` feeds uniform
`cond_g ≥ c_g (1 - tau_g)`, uniform `F'` floor, iterable `rho < 1`
toward `StepOnS`/`open_steps_iff` for
`noDivergentOrbit`/`noNontrivialCycle`; supports only, Collatz not
proved.
-/

namespace SurvivalFloor

open CgEnumeration TauReduction Finset

/-- Good-key survival floors, rounded down at 6dp (see header). -/
noncomputable def sg (g : ℤ) : ℝ :=
  if g = -2 then 629913 / 1000000
  else if g = -1 then 565169 / 1000000
  else if g = 0 then 496473 / 1000000
  else if g = 1 then 615557 / 1000000
  else 0

theorem sg_pos {g : ℤ} (hg : g = -2 ∨ g = -1 ∨ g = 0 ∨ g = 1) :
    0 < sg g := by
  rcases hg with rfl | rfl | rfl | rfl <;> simp [sg]

/-- Survival in counts form: `cnt k oa` alive leaves of basis index
`k` and ones-count `oa`. -/
noncomputable def survSum (cnt : ℕ → ℕ → ℕ) (p m : ℝ) : ℝ :=
  ∑ x ∈ Finset.range 5 ×ˢ Finset.range 5,
    cnt x.1 x.2 * (basis p x.1 * (1 + (x.2 - 4 * p) / m))

/-- Survival is affine in `1 / m`: `survSum = A + B / m`. -/
theorem survSum_eq_affine (cnt : ℕ → ℕ → ℕ) (p m : ℝ) :
    survSum cnt p m
      = (∑ x ∈ Finset.range 5 ×ˢ Finset.range 5,
          cnt x.1 x.2 * basis p x.1)
        + (∑ x ∈ Finset.range 5 ×ˢ Finset.range 5,
            cnt x.1 x.2 * (basis p x.1 * (x.2 - 4 * p))) / m := by
  rw [Finset.sum_div]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  field_simp

/-- Endpoint reduction, interval regime `m ∈ [m1, m2]`. -/
theorem survival_ge_of_endpoints {A B m m1 m2 s : ℝ}
    (hm1 : 0 < m1) (h1 : m1 ≤ m) (h2 : m ≤ m2)
    (he1 : s ≤ A + B / m1) (he2 : s ≤ A + B / m2) :
    s ≤ A + B / m :=
  le_trans (le_min he1 he2) (affine_inv_min_interval hm1 h1 h2)

/-- Endpoint reduction, ray regime `m ≥ m1` with limit floor. -/
theorem survival_ge_of_ray {A B m m1 s : ℝ}
    (hm1 : 0 < m1) (h1 : m1 ≤ m)
    (he1 : s ≤ A + B / m1) (hA : s ≤ A) :
    s ≤ A + B / m :=
  le_trans (le_min he1 hA) (affine_inv_min_ray hm1 h1)

end SurvivalFloor
