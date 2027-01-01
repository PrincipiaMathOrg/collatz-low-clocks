import Mathlib

/-!
Abstract block-dictionary cap and E20 elasticity lemmas.

Census/bin values are explicit numeric instantiations of the stated cost
formula only (note n-2f5c9328a4); no census identification and no persistence
is established here.
-/

namespace BlockDictionaryCapE20

/-- Block-dictionary cost in bits: index term plus per-entry term. -/
def cost (nblocks w D k e : ℕ) : ℕ :=
  nblocks * w + D * 2 ^ k * e

theorem cost_mono_w {nblocks w w' D k e : ℕ} (h : w ≤ w') :
    cost nblocks w D k e ≤ cost nblocks w' D k e := by
  unfold cost
  exact Nat.add_le_add (Nat.mul_le_mul le_rfl h) le_rfl

theorem cost_mono_D {nblocks w D D' k e : ℕ} (h : D ≤ D') :
    cost nblocks w D k e ≤ cost nblocks w D' k e := by
  unfold cost
  exact Nat.add_le_add le_rfl
    (Nat.mul_le_mul (Nat.mul_le_mul h le_rfl) le_rfl)

theorem cost_mono {nblocks w w' D D' k e : ℕ} (hw : w ≤ w') (hD : D ≤ D') :
    cost nblocks w D k e ≤ cost nblocks w' D' k e :=
  le_trans (cost_mono_w hw) (cost_mono_D hD)

/-- If `D` is feasible and `D + 1` is not (at fixed index width `w`),
then `D` is the maximum feasible dictionary size at that width. -/
theorem max_feasible {nblocks w D k e B : ℕ}
    (_hD : cost nblocks w D k e ≤ B)
    (hnext : B < cost nblocks w (D + 1) k e)
    {D' : ℕ} (hDD' : D ≤ D') (hD' : cost nblocks w D' k e ≤ B) :
    D' = D := by
  by_contra hne
  have hlt : D + 1 ≤ D' := by omega
  have hmono := cost_mono_D (nblocks := nblocks) (w := w) (k := k) (e := e) hlt
  omega

/-- Width-growing form: any larger dictionary whose index width is at least
the width at the cap is infeasible once `cap + 1` is infeasible at cap width.
This is the form matching `w = ceil (log2 D)`, which is monotone in `D`. -/
theorem infeasible_of_gt {nblocks w w' D D' k e B : ℕ}
    (hnext : B < cost nblocks w (D + 1) k e)
    (hw : w ≤ w') (hD : D < D') :
    B < cost nblocks w' D' k e := by
  have hmono : cost nblocks w (D + 1) k e ≤ cost nblocks w' D' k e :=
    cost_mono hw (by omega)
  omega

/-- Bin caps, `e = 17`, budget `8388608` bits: `k = 8, 10, 12, 14`,
caps `1596, 464, 119, 30`, index widths at cap `11, 9, 7, 5`.
Each entry is `cost cap ≤ budget < cost (cap + 1)` at the stated width. -/
theorem bin_caps :
    (cost (2 ^ (25 - 8)) 11 1596 8 17 ≤ 8388608 ∧
      8388608 < cost (2 ^ (25 - 8)) 11 (1596 + 1) 8 17) ∧
    (cost (2 ^ (25 - 10)) 9 464 10 17 ≤ 8388608 ∧
      8388608 < cost (2 ^ (25 - 10)) 9 (464 + 1) 10 17) ∧
    (cost (2 ^ (25 - 12)) 7 119 12 17 ≤ 8388608 ∧
      8388608 < cost (2 ^ (25 - 12)) 7 (119 + 1) 12 17) ∧
    (cost (2 ^ (25 - 14)) 5 30 14 17 ≤ 8388608 ∧
      8388608 < cost (2 ^ (25 - 14)) 5 (30 + 1) 14 17) := by
  decide

/-- Value caps, `e = 11`, budget `8388608` bits: `k = 8, 10, 12, 14`,
caps `2420, 715, 184, 46`, index widths at cap `12, 10, 8, 6`. -/
theorem value_caps :
    (cost (2 ^ (25 - 8)) 12 2420 8 11 ≤ 8388608 ∧
      8388608 < cost (2 ^ (25 - 8)) 12 (2420 + 1) 8 11) ∧
    (cost (2 ^ (25 - 10)) 10 715 10 11 ≤ 8388608 ∧
      8388608 < cost (2 ^ (25 - 10)) 10 (715 + 1) 10 11) ∧
    (cost (2 ^ (25 - 12)) 8 184 12 11 ≤ 8388608 ∧
      8388608 < cost (2 ^ (25 - 12)) 8 (184 + 1) 12 11) ∧
    (cost (2 ^ (25 - 14)) 6 46 14 11 ≤ 8388608 ∧
      8388608 < cost (2 ^ (25 - 14)) 6 (46 + 1) 14 11) := by
  decide

/-- E20 budget function. -/
def E20 (a b : ℚ) : ℚ :=
  (10 + 10 * a) / (1 - b)

theorem E20_mono_a {a a' b : ℚ} (hb : b < 1) (h : a ≤ a') :
    E20 a b ≤ E20 a' b := by
  have h1 : (0 : ℚ) < 1 - b := by linarith
  unfold E20
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1.le)

theorem E20_mono_b {a b b' : ℚ} (ha : 0 ≤ a) (hb' : b' < 1) (h : b ≤ b') :
    E20 a b ≤ E20 a b' := by
  have h1 : (0 : ℚ) < 1 - b' := by linarith
  have h2 : (0 : ℚ) ≤ 10 + 10 * a := by linarith
  unfold E20
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h1 (by linarith)) h2

theorem E20_floor {a b : ℚ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb : b < 1) :
    10 + 10 * a ≤ E20 a b := by
  have h1 : (0 : ℚ) < 1 - b := by linarith
  unfold E20
  rw [le_div_iff₀ h1]
  have hprod : (0 : ℚ) ≤ (10 + 10 * a) * b :=
    mul_nonneg (by linarith) hb0
  nlinarith

/-- Finite-difference form in `a`: exact slope `10 / (1 - b)`. -/
theorem E20_diff_a (a h b : ℚ) (hb : b < 1) :
    E20 (a + h) b - E20 a b = 10 * h / (1 - b) := by
  have h1 : (1 : ℚ) - b ≠ 0 := by linarith
  unfold E20
  field_simp
  ring

/-- Finite-difference form in `b`. -/
theorem E20_diff_b (a b h : ℚ) (hb : b < 1) (hb' : b + h < 1) :
    E20 a (b + h) - E20 a b =
      (10 + 10 * a) * h / ((1 - (b + h)) * (1 - b)) := by
  have h1 : (1 : ℚ) - b ≠ 0 := by linarith
  have h2 : (1 : ℚ) - (b + h) ≠ 0 := by linarith
  unfold E20
  field_simp
  ring

/-- Elasticity in `a`, as a field identity: `a / E20 * (10 / (1 - b))`
(the exact `a`-slope from `E20_diff_a`) equals `a / (1 + a)`. -/
theorem E20_elasticity_a {a b : ℚ} (ha : 0 ≤ a) (hb : b < 1) :
    a * (10 / (1 - b)) / E20 a b = a / (1 + a) := by
  have h1 : (1 : ℚ) - b ≠ 0 := by linarith
  have h2 : (1 : ℚ) + a ≠ 0 := by linarith
  have h3 : (10 : ℚ) + 10 * a ≠ 0 := by linarith
  unfold E20
  field_simp

/-- Elasticity in `b`, as a field identity: `b / E20 * ((10 + 10a) / (1 - b)^2)`
equals `b / (1 - b)`. -/
theorem E20_elasticity_b {a b : ℚ} (ha : 0 ≤ a) (hb : b < 1) :
    b * ((10 + 10 * a) / (1 - b) ^ 2) / E20 a b = b / (1 - b) := by
  have h1 : (1 : ℚ) - b ≠ 0 := by linarith
  have h3 : (10 : ℚ) + 10 * a ≠ 0 := by linarith
  unfold E20
  field_simp

end BlockDictionaryCapE20
