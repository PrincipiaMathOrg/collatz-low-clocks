import Collatz.Community.Ledger.OneFamilyComponentMinimum

/-!
# Residue classes that contain no component minimum

`T = shortcutStep`: `T x = x/2` for even `x`, `(3x+1)/2` for odd `x`.
A component minimum (`OneFamilyComponentMinimum.ComponentMin m`) is an `m` with `m ≤ y` for
every positive `y` whose orbit meets the orbit of `m` (`Joined m y`: `T^i m = T^j y`).

For each class below an explicit backward-gap word builds a smaller positive predecessor
`z < m` with `T^A z = m` (`A` = sum of the gaps). One backward letter `g` sends `X` to
`(2^g X - 1)/3`; forward, `T` takes `(2^g X - 1)/3` (odd) to `2^(g-1) X` and then halves
`g - 1` times.

| class       | word          | `z` (with `m = c t + r`) | `z` from `m`        | `A` |
|-------------|---------------|--------------------------|---------------------|-----|
| 2 mod 3     | (1)           | `2t + 1`                 | `(2m - 1)/3`        | 1   |
| 4 mod 9     | (2,1)         | `8t + 3`                 | `(8m - 5)/9`        | 3   |
| 10 mod 81   | (2,2,1,1)     | `64t + 7`                | `(64m - 73)/81`     | 6   |
| 433 mod 729 | (2,2,2,1,1,1) | `512t + 303`             | `(512m - 809)/729`  | 9   |
| 604 mod 729 | (2,2,1,2,1,1) | `512t + 423`             | `(512m - 881)/729`  | 9   |

In every row `0 < z < m` for all `t ≥ 0`, so no small cases are needed, and `T^A z = m`
(so `j = A`, `k = 0` in `T^j z = T^k m`).

Prior art: the classes 2 mod 3 and 4 mod 9 (words (1) and (2,1)) are in the swarm note
lagrange-extremal (§1.1, 28 Dec). The classes 10 mod 81, 433 mod 729 and 604 mod 729 are the
new part (swarm backward-tree, confirmed exactly by critic-439). Main theorem:
`componentMin_residue_exclusions`.
-/

namespace CollatzConjecture.ComponentMinResidueExclusions

open OneFamilyComponentMinimum

theorem step_odd {x y : ℕ} (k : ℕ) (hx : x = 2 * k + 1) (hy : y = 3 * k + 2) :
    shortcutStep x = y := by
  subst hx hy
  have h : ¬ Even (2 * k + 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
  rw [shortcutStep, ite_eq_right h]
  omega

theorem step_even {x y : ℕ} (hx : x = 2 * y) : shortcutStep x = y := by
  subst hx
  have h : Even (2 * y) := ⟨y, by ring⟩
  rw [shortcutStep, ite_eq_left h]
  omega

/-- Class `2 mod 3`, word `(1)`: `T (2t+1) = 3t+2`. -/
theorem pred_mod3 (t : ℕ) : shortcutStep^[1] (2 * t + 1) = 3 * t + 2 := by
  change shortcutStep (2 * t + 1) = _
  exact step_odd t rfl rfl

/-- Class `4 mod 9`, word `(2,1)`: `T^3 (8t+3) = 9t+4`. -/
theorem pred_mod9 (t : ℕ) : shortcutStep^[3] (8 * t + 3) = 9 * t + 4 := by
  change shortcutStep (shortcutStep (shortcutStep (8 * t + 3))) = _
  rw [step_odd (x := 8 * t + 3) (y := 12 * t + 5) (4 * t + 1) (by ring) (by ring),
    step_odd (x := 12 * t + 5) (y := 18 * t + 8) (6 * t + 2) (by ring) (by ring),
    step_even (x := 18 * t + 8) (y := 9 * t + 4) (by ring)]

/-- Class `10 mod 81`, word `(2,2,1,1)`: `T^6 (64t+7) = 81t+10`. -/
theorem pred_mod81 (t : ℕ) : shortcutStep^[6] (64 * t + 7) = 81 * t + 10 := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (64 * t + 7)))))) = _
  rw [step_odd (x := 64 * t + 7) (y := 96 * t + 11) (32 * t + 3) (by ring) (by ring),
    step_odd (x := 96 * t + 11) (y := 144 * t + 17) (48 * t + 5) (by ring) (by ring),
    step_odd (x := 144 * t + 17) (y := 216 * t + 26) (72 * t + 8) (by ring) (by ring),
    step_even (x := 216 * t + 26) (y := 108 * t + 13) (by ring),
    step_odd (x := 108 * t + 13) (y := 162 * t + 20) (54 * t + 6) (by ring) (by ring),
    step_even (x := 162 * t + 20) (y := 81 * t + 10) (by ring)]

/-- Class `433 mod 729`, word `(2,2,2,1,1,1)`: `T^9 (512t+303) = 729t+433`. -/
theorem pred_mod729_433 (t : ℕ) : shortcutStep^[9] (512 * t + 303) = 729 * t + 433 := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (shortcutStep (shortcutStep (shortcutStep (512 * t + 303))))))))) = _
  rw [step_odd (x := 512 * t + 303) (y := 768 * t + 455) (256 * t + 151) (by ring) (by ring),
    step_odd (x := 768 * t + 455) (y := 1152 * t + 683) (384 * t + 227) (by ring) (by ring),
    step_odd (x := 1152 * t + 683) (y := 1728 * t + 1025) (576 * t + 341) (by ring) (by ring),
    step_odd (x := 1728 * t + 1025) (y := 2592 * t + 1538) (864 * t + 512) (by ring) (by ring),
    step_even (x := 2592 * t + 1538) (y := 1296 * t + 769) (by ring),
    step_odd (x := 1296 * t + 769) (y := 1944 * t + 1154) (648 * t + 384) (by ring) (by ring),
    step_even (x := 1944 * t + 1154) (y := 972 * t + 577) (by ring),
    step_odd (x := 972 * t + 577) (y := 1458 * t + 866) (486 * t + 288) (by ring) (by ring),
    step_even (x := 1458 * t + 866) (y := 729 * t + 433) (by ring)]

/-- Class `604 mod 729`, word `(2,2,1,2,1,1)`: `T^9 (512t+423) = 729t+604`. -/
theorem pred_mod729_604 (t : ℕ) : shortcutStep^[9] (512 * t + 423) = 729 * t + 604 := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (shortcutStep (shortcutStep (shortcutStep (512 * t + 423))))))))) = _
  rw [step_odd (x := 512 * t + 423) (y := 768 * t + 635) (256 * t + 211) (by ring) (by ring),
    step_odd (x := 768 * t + 635) (y := 1152 * t + 953) (384 * t + 317) (by ring) (by ring),
    step_odd (x := 1152 * t + 953) (y := 1728 * t + 1430) (576 * t + 476) (by ring) (by ring),
    step_even (x := 1728 * t + 1430) (y := 864 * t + 715) (by ring),
    step_odd (x := 864 * t + 715) (y := 1296 * t + 1073) (432 * t + 357) (by ring) (by ring),
    step_odd (x := 1296 * t + 1073) (y := 1944 * t + 1610) (648 * t + 536) (by ring) (by ring),
    step_even (x := 1944 * t + 1610) (y := 972 * t + 805) (by ring),
    step_odd (x := 972 * t + 805) (y := 1458 * t + 1208) (486 * t + 402) (by ring) (by ring),
    step_even (x := 1458 * t + 1208) (y := 729 * t + 604) (by ring)]

/-- A positive `z < m` with `T^A z = m` gives a smaller orbit meeting `m`'s. -/
theorem hasSmaller_of_pred {m z A : ℕ} (hz : 0 < z) (hlt : z < m)
    (h : shortcutStep^[A] z = m) : HasSmaller m :=
  ⟨z, hz, hlt, 0, A, by simpa using h.symm⟩

/-- Every `m` in one of the five classes has an explicit smaller positive `z`
with `T^A z = m`. -/
theorem hasSmaller_of_residue (m : ℕ)
    (h : m % 3 = 2 ∨ m % 9 = 4 ∨ m % 81 = 10 ∨ m % 729 = 433 ∨ m % 729 = 604) :
    HasSmaller m := by
  rcases h with h | h | h | h | h
  · exact hasSmaller_of_pred (m := m) (z := 2 * (m / 3) + 1) (A := 1) (by omega) (by omega)
      (by rw [pred_mod3 (m / 3)]; omega)
  · exact hasSmaller_of_pred (m := m) (z := 8 * (m / 9) + 3) (A := 3) (by omega) (by omega)
      (by rw [pred_mod9 (m / 9)]; omega)
  · exact hasSmaller_of_pred (m := m) (z := 64 * (m / 81) + 7) (A := 6) (by omega) (by omega)
      (by rw [pred_mod81 (m / 81)]; omega)
  · exact hasSmaller_of_pred (m := m) (z := 512 * (m / 729) + 303) (A := 9) (by omega) (by omega)
      (by rw [pred_mod729_433 (m / 729)]; omega)
  · exact hasSmaller_of_pred (m := m) (z := 512 * (m / 729) + 423) (A := 9) (by omega) (by omega)
      (by rw [pred_mod729_604 (m / 729)]; omega)

/-- **Residue exclusions for component minima.** If no positive `z < m` has an orbit meeting
the orbit of `m` under `T` (`ComponentMin m`), then `m ≢ 2 (mod 3)`, `m ≢ 4 (mod 9)`,
`m ≢ 10 (mod 81)`, `m ≢ 433 (mod 729)` and `m ≢ 604 (mod 729)`.
The mod 3 and mod 9 exclusions are known (swarm note lagrange-extremal, §1.1); the mod 81 and
mod 729 classes are new (backward-tree, critic-439). Each class has an explicit predecessor
word: (1), (2,1), (2,2,1,1), (2,2,2,1,1,1), (2,2,1,2,1,1). -/
theorem componentMin_residue_exclusions {m : ℕ} (hmin : ComponentMin m) :
    m % 3 ≠ 2 ∧ m % 9 ≠ 4 ∧ m % 81 ≠ 10 ∧ m % 729 ≠ 433 ∧ m % 729 ≠ 604 := by
  have key : ¬ (m % 3 = 2 ∨ m % 9 = 4 ∨ m % 81 = 10 ∨ m % 729 = 433 ∨ m % 729 = 604) :=
    fun h => (not_hasSmaller_iff.mpr hmin) (hasSmaller_of_residue m h)
  omega

end CollatzConjecture.ComponentMinResidueExclusions
