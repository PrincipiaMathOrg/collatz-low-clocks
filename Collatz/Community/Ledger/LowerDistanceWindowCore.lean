import Mathlib.Tactic

-- 31-step lower distance, eighth staged slice
-- (lean-dc3552f33c67; seven prior LowerDistance slices landed).
-- Distinct exact arithmetic and window interfaces with
-- hypotheses explicit.
-- NOT established: 31-step lower distance for normalized
-- (15,-5791591), forward/reverse search, exact invariant,
-- interval-envelope checker validation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceWindowCore

theorem coordinate_window_residues :
    5791591 % 67 = 44 ∧ 5791591 % 71 = 50 ∧
    5791591 % 73 = 63 ∧ 5791591 % 79 = 22 ∧
    5791591 % 83 = 17 ∧ 5791591 % 89 = 5 ∧
    5791591 % 97 = 12 := by
  norm_num

theorem window_arithmetic :
    3 ^ 15 = 14348907 ∧ 2 ^ 16 = 65536 ∧
    15 + 16 = 31 ∧ 31 - 15 = 16 := by
  norm_num

/-- Three-window interface: no hit in [0,10), [10,20), [20,31)
    gives no hit below 31, all inputs explicit. -/
theorem three_window_form {hit : ℕ → Prop}
    (h1 : ∀ s, s < 10 → ¬ hit s)
    (h2 : ∀ s, 10 ≤ s → s < 20 → ¬ hit s)
    (h3 : ∀ s, 20 ≤ s → s < 31 → ¬ hit s) :
    ∀ s, s < 31 → ¬ hit s := by
  intro s hs
  by_cases ha : s < 10
  · exact h1 s ha
  · by_cases hb : s < 20
    · exact h2 s (by omega) hb
    · exact h3 s (by omega) hs

/-- Envelope monotonicity form: an envelope bound at radius
    r implies the bound at any larger radius. -/
theorem envelope_mono_form {d r R : ℕ}
    (h : d ≤ r) (hr : r ≤ R) :
    d ≤ R :=
  le_trans h hr

/-- Invariant preservation form: an invariant holding at step
    0 and preserved each step holds at step 31. -/
theorem invariant_31_form {P : ℕ → Prop}
    (h0 : P 0) (hstep : ∀ n, P n → P (n + 1)) :
    P 31 := by
  have h : ∀ n, P n := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih => exact hstep k ih
  exact h 31

end CollatzConjecture.LowerDistanceWindowCore
