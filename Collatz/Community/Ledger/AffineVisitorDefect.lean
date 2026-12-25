import Collatz.Community.Ledger.ShortcutBasics
open CollatzConjecture

namespace AffineVisitorDefect

theorem step_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have : ¬ Even n := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

theorem step_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have : Even n := by rw [Nat.even_iff]; exact h
  simp [shortcutStep, this]

/-- 4n+1 merger: for `z ≡ 5 [MOD 8]`, three shortcut steps from `z` equal one step from `(z-1)/4`
(score identity `K((z-1)/4) = K(z)/4`). -/
theorem merger_five_mod_eight (z : ℕ) (hz : z % 8 = 5) :
    shortcutStep (shortcutStep (shortcutStep z)) = shortcutStep ((z - 1) / 4) := by
  rw [step_odd z (by omega), step_even ((3 * z + 1) / 2) (by omega),
    step_even ((3 * z + 1) / 2 / 2) (by omega), step_odd ((z - 1) / 4) (by omega)]
  omega

/-- Defect recursion of an affine visitor, both odd: `2(D·Ty − N·Tx) = 3(D·y − N·x) + (D − N)`. -/
theorem defect_odd_odd (D N x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 1) :
    2 * ((D : ℤ) * shortcutStep y - N * shortcutStep x)
      = 3 * ((D : ℤ) * y - N * x) + (D - N) := by
  rw [step_odd x hx, step_odd y hy]
  have hx2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
  have hy2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
  have a : (2 : ℤ) * (((3 * x + 1) / 2 : ℕ) : ℤ) = 3 * x + 1 := by exact_mod_cast hx2
  have b : (2 : ℤ) * (((3 * y + 1) / 2 : ℕ) : ℤ) = 3 * y + 1 := by exact_mod_cast hy2
  linear_combination (D : ℤ) * b - (N : ℤ) * a

/-- Defect recursion, both even: `2(D·Ty − N·Tx) = D·y − N·x`. -/
theorem defect_even_even (D N x y : ℕ) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    2 * ((D : ℤ) * shortcutStep y - N * shortcutStep x) = (D : ℤ) * y - N * x := by
  rw [step_even x hx, step_even y hy]
  have hx2 : 2 * (x / 2) = x := by omega
  have hy2 : 2 * (y / 2) = y := by omega
  have a : (2 : ℤ) * ((x / 2 : ℕ) : ℤ) = x := by exact_mod_cast hx2
  have b : (2 : ℤ) * ((y / 2 : ℕ) : ℤ) = y := by exact_mod_cast hy2
  linear_combination (D : ℤ) * b - (N : ℤ) * a

end AffineVisitorDefect
