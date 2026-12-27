import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# m70 root relation: `rho1 t = 3 * rho0 t - 4`

Formalizes the exact root-label identity in tcejvan19's note
`n-5a841afefd`. This is verification/formalization of that computation,
not a new mechanism, and it discharges neither row-314 callback.

The two m70 singleton root labels are `(A0, K0) = (123808502879, 24)`
and `(A1, K1) = (371425508633, 25)`. Writing
`rho0 t = A0 + 3 ^ K0 * t` and `rho1 t = A1 + 3 ^ K1 * t` for a shared
integer parameter `t`, the intercept relation `A1 = 3 * A0 - 4` together
with the coefficient relation `3 ^ K1 = 3 * 3 ^ K0` (that is,
`3 ^ 25 = 3 * 3 ^ 24`) gives `rho1 t = 3 * rho0 t - 4` for every
integer `t`, with no restriction on the sign or size of `t`.

Connection to Collatz: this serves `noDivergentOrbit` /
`noNontrivialCycle` only as an exact input to the line-nine NEVER
isolation argument, which would give `Q (B t)` toward
`Remaining` / `open_steps_iff`. Remaining explicit links: identification
of `rho0` / `rho1` with the actual m70 pool root labels and their
component/type data, the NEVER isolation decision for these roots
(including the absent `n1_eff` supply for the unnamed points), the
`(P^l)` per-point completion, composition toward `Q (B t)` /
`Remaining`, and both row-314 callbacks. Collatz is not proved.
-/

namespace M70RootRelation

/-- First m70 root intercept. -/
def A0 : ℤ := 123808502879

/-- First m70 root exponent. -/
def K0 : ℕ := 24

/-- Second m70 root intercept. -/
def A1 : ℤ := 371425508633

/-- Second m70 root exponent. -/
def K1 : ℕ := 25

/-- The first root line, parametrized by the shared integer `t`. -/
def rho0 (t : ℤ) : ℤ := A0 + 3 ^ K0 * t

/-- The second root line, parametrized by the shared integer `t`. -/
def rho1 (t : ℤ) : ℤ := A1 + 3 ^ K1 * t

/-- Intercept relation between the two root labels. -/
theorem A1_eq : A1 = 3 * A0 - 4 := by
  unfold A1 A0
  norm_num

/-- Exponent relation between the two root labels. -/
theorem K1_eq : K1 = K0 + 1 := rfl

/-- Coefficient relation: the second slope is three times the first. -/
theorem slope_eq : (3 : ℤ) ^ K1 = 3 * 3 ^ K0 := by
  unfold K1 K0
  ring

/-- General template: labels related by `a1 = 3 * a0 - 4` and
`k1 = k0 + 1` give affine lines related by `x ↦ 3 * x - 4` at every
shared parameter value. -/
theorem affine_relation {a0 a1 : ℤ} {k0 k1 : ℕ}
    (ha : a1 = 3 * a0 - 4) (hk : k1 = k0 + 1) (t : ℤ) :
    a1 + 3 ^ k1 * t = 3 * (a0 + 3 ^ k0 * t) - 4 := by
  rw [ha, hk, pow_succ]
  ring

/-- Main identity: `rho1 t = 3 * rho0 t - 4` for every integer `t`. -/
theorem rho1_eq (t : ℤ) : rho1 t = 3 * rho0 t - 4 := by
  unfold rho1 rho0
  exact affine_relation A1_eq K1_eq t

/-- Difference form of the main identity. -/
theorem rho1_sub (t : ℤ) : rho1 t - 3 * rho0 t = -4 := by
  rw [rho1_eq]
  ring

/-- Value transfer: `rho1 t = c` exactly when `3 * rho0 t = c + 4`.
This is the form used to read a type/value `c` on the second root
back to a condition on the first root. -/
theorem rho1_eq_iff (t c : ℤ) : rho1 t = c ↔ 3 * rho0 t = c + 4 := by
  rw [rho1_eq]
  constructor <;> intro h <;> omega

/-- In particular, a shared value `c` on both roots forces `c = 2`:
if `rho0 t = rho1 t` then that common value is `2`. -/
theorem eq_of_rho_eq {t : ℤ} (h : rho0 t = rho1 t) : rho0 t = 2 := by
  rw [rho1_eq] at h
  have key : ∀ x : ℤ, x = 3 * x - 4 → x = 2 := by
    intro x hx
    linarith
  exact key _ h

#print axioms A1_eq
#print axioms slope_eq
#print axioms affine_relation
#print axioms rho1_eq
#print axioms rho1_sub
#print axioms rho1_eq_iff
#print axioms eq_of_rho_eq

end M70RootRelation
