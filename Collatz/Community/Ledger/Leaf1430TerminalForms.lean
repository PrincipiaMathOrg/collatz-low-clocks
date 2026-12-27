import Collatz.Ledger.MixedResiduesMore

/-!
# Affine forms of the unique 1430 terminal pair (n-c5341fbc9d)

For `H*(u) = 2709673426 + 2717908992 u` and `C(u) = 173419099282 + 173946175488 u`
(`H* < C` for every `u`), the shortcut map `T` gives, for every `u`,

* `T^31 C = 42916285 + 3^16 u = T^25 (9H* - 1)` (lower contact),
* `T^31 (9C - 1) = 128748854 + 3^17 u`, `T^25 H* = 10428657194 + 3^21 u`.

Each is `shortcutIterate_add_pow` (slope valuations `31, 25`) plus a kernel check of the
base iterate and slope.
-/

namespace CollatzConjecture.Leaf1430TerminalForms


open Function

def H (u : ℕ) : ℕ := 2709673426 + 2717908992 * u
def C (u : ℕ) : ℕ := 173419099282 + 173946175488 * u

theorem H_lt_C (u : ℕ) : H u < C u := by unfold H C; nlinarith

theorem C_form (u : ℕ) : shortcutStep^[31] (C u) = 42916285 + 3 ^ 16 * u := by
  have e : C u = 173419099282 + 2 ^ 31 * (81 * u) := by unfold C; ring
  have h1 : shortcutStep^[31] 173419099282 = 42916285 := by decide +kernel
  have h2 : shortcutSlope 31 173419099282 = 531441 := by decide +kernel
  rw [e, shortcutIterate_add_pow, h1, h2]; ring

theorem nineH_form (u : ℕ) : shortcutStep^[25] (9 * H u - 1) = 42916285 + 3 ^ 16 * u := by
  have e : 9 * H u - 1 = 24387060833 + 2 ^ 25 * (729 * u) := by unfold H; omega
  have h1 : shortcutStep^[25] 24387060833 = 42916285 := by decide +kernel
  have h2 : shortcutSlope 25 24387060833 = 59049 := by decide +kernel
  rw [e, shortcutIterate_add_pow, h1, h2]; ring

theorem nineC_form (u : ℕ) : shortcutStep^[31] (9 * C u - 1) = 128748854 + 3 ^ 17 * u := by
  have e : 9 * C u - 1 = 1560771893537 + 2 ^ 31 * (729 * u) := by unfold C; omega
  have h1 : shortcutStep^[31] 1560771893537 = 128748854 := by decide +kernel
  have h2 : shortcutSlope 31 1560771893537 = 177147 := by decide +kernel
  rw [e, shortcutIterate_add_pow, h1, h2]; ring

theorem H_form (u : ℕ) : shortcutStep^[25] (H u) = 10428657194 + 3 ^ 21 * u := by
  have e : H u = 2709673426 + 2 ^ 25 * (81 * u) := by unfold H; ring
  have h1 : shortcutStep^[25] 2709673426 = 10428657194 := by decide +kernel
  have h2 : shortcutSlope 25 2709673426 = 129140163 := by decide +kernel
  rw [e, shortcutIterate_add_pow, h1, h2]; ring

/-- The lower contact `T^31 C = T^25 (9H* - 1)` for every `u`. -/
theorem lower_contact (u : ℕ) :
    shortcutStep^[31] (C u) = shortcutStep^[25] (9 * H u - 1) := by
  rw [C_form, nineH_form]

end CollatzConjecture.Leaf1430TerminalForms
