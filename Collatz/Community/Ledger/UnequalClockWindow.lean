import Mathlib
import Collatz.Community.Ledger.UnequalClockLowerTrace

/-!
# The bitlength window for `N₂` (n-4ee0ace044 §2)

`T` at least halves (`n ≤ 2·T n`), so after the trace value at `r`, any further `j` steps keep
the `N₂ = 2^(h-2) w - 1` orbit above every `L` with `2^j L ≤ 3^⌊(r-11)/2⌋ · X/2^r`,
`X = 3^(h+2) w - 1`. This is the "even pure halving for `m - r` further steps cannot cross
below `N₂`" step, stated with an explicit inequality in place of `M`.
-/

namespace CollatzConjecture.UnequalClockWindow

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockUpperArm
  CollatzConjecture.UnequalClockLowerTrace

theorem le_two_T (n : ℕ) : n ≤ 2 * T n := by
  unfold T; split_ifs <;> omega

theorem iter_ge (j : ℕ) : ∀ y, y ≤ 2 ^ j * T^[j] y := by
  induction j with
  | zero => intro y; simp
  | succ j ih =>
    intro y
    rw [Function.iterate_succ_apply, pow_succ]
    have h1 := le_two_T y
    have h2 := ih (T y)
    calc y ≤ 2 * T y := h1
      _ ≤ 2 * (2 ^ j * T^[j] (T y)) := Nat.mul_le_mul_left 2 h2
      _ = 2 ^ j * 2 * T^[j] (T y) := by ring

theorem after {r j L z : ℕ} (hL : 2 ^ j * L ≤ T^[r] z) : L ≤ T^[r + j] z := by
  rw [show r + j = j + r by omega, Function.iterate_add_apply]
  have := iter_ge j (T^[r] z)
  exact Nat.le_of_mul_le_mul_left (hL.trans this) (by positivity)

theorem trace_lower {X r : ℕ} (hd : 2 ^ r ∣ X) (h3 : X % 81 = 80) (hr : 11 ≤ r) :
    3 ^ ((r - 11) / 2) * (X / 2 ^ r) ≤ T^[r] ((X - 80) / 81) := by
  by_cases hp : r % 2 = 1
  · have := trace_even hd h3 (k := (r - 11) / 2) (by omega)
    rw [show 11 + 2 * ((r - 11) / 2) = r by omega] at this
    rw [this]; omega
  · have := trace_odd hd h3 (k := (r - 12) / 2) (by omega)
    rw [show 12 + 2 * ((r - 12) / 2) = r by omega] at this
    rw [this]
    have hp3 : 3 ^ ((r - 11) / 2) ≤ 3 ^ ((r - 12) / 2 + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul_right (X / 2 ^ r) hp3
    omega

/-- **Window for `N₂`**: past the clock `r`, `j` more steps stay above `L` whenever
`2^j L ≤ 3^⌊(r-11)/2⌋ · X / 2^r`. -/
theorem window_N2 {h w r j L : ℕ} (hw : 0 < w) (hh : 2 ≤ h) (hr : 11 ≤ r)
    (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1)
    (hL : 2 ^ j * L ≤ 3 ^ ((r - 11) / 2) * ((3 ^ (h + 2) * w - 1) / 2 ^ r)) :
    L ≤ T^[(h - 2) + (r + j)] (2 ^ (h - 2) * w - 1) := by
  rw [show (h - 2) + (r + j) = (r + j) + (h - 2) by omega, Function.iterate_add_apply,
    from_N2 hw hh]
  exact after (hL.trans (trace_lower hd (X_mod hw hh) hr))

end CollatzConjecture.UnequalClockWindow
