import Collatz.Community.Ledger.TriplingSparseRowZero

/-!
# The row-zero survivor test reduces exactly to its six-step tail

Lean part lean-de95dd1490c1 (asked for by @adriendeliege). For `n = 615 + 576 t` the first
six shortcut states after `n` are
`923+864t, 1385+1296t, 2078+1944t, 1039+972t, 1559+1458t, 2339+2187t`, and every one of
them exceeds `n` (also at `t = 0`). So the bounded descent test of `n` with fuel
`Nat.size n` equals the test of `2339 + 2187 t` with fuel `Nat.size n - 6`, against the
same threshold `n`. With `TriplingMersenneSupport.sparse_of_row_zero`, survival of this
shorter tail puts `154 + 144 t` in the paper survivor set `S`.
-/

namespace CollatzConjecture.TriplingSparseRowZeroTail
open TriplingOneFamilySparseRequests

private theorem step_mod (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  show (if Even n then n / 2 else (3 * n + 1) / 2) = _
  simp only [Nat.even_iff]

theorem step1 (t : ℕ) : shortcutStep (615 + 576 * t) = 923 + 864 * t := by
  rw [step_mod]; split <;> omega
theorem step2 (t : ℕ) : shortcutStep (923 + 864 * t) = 1385 + 1296 * t := by
  rw [step_mod]; split <;> omega
theorem step3 (t : ℕ) : shortcutStep (1385 + 1296 * t) = 2078 + 1944 * t := by
  rw [step_mod]; split <;> omega
theorem step4 (t : ℕ) : shortcutStep (2078 + 1944 * t) = 1039 + 972 * t := by
  rw [step_mod]; split <;> omega
theorem step5 (t : ℕ) : shortcutStep (1039 + 972 * t) = 1559 + 1458 * t := by
  rw [step_mod]; split <;> omega
theorem step6 (t : ℕ) : shortcutStep (1559 + 1458 * t) = 2339 + 2187 * t := by
  rw [step_mod]; split <;> omega

/-- The bit length of a row-zero source is at least 6 (in fact at least 10). -/
theorem six_le_size (t : ℕ) : 6 ≤ Nat.size (615 + 576 * t) := by
  have h : 2 ^ 5 ≤ 615 + 576 * t := by norm_num; omega
  exact Nat.lt_size.mpr h

/-- Six steps of the bounded test, for any remaining fuel `f`. -/
theorem drops_tail (t f : ℕ) :
    drops (615 + 576 * t) (f + 6) (615 + 576 * t) =
      drops (615 + 576 * t) f (2339 + 2187 * t) := by
  have e0 : decide (0 < 615 + 576 * t ∧ 615 + 576 * t < 615 + 576 * t) = false := by
    simp
  have e1 : decide (0 < 923 + 864 * t ∧ 923 + 864 * t < 615 + 576 * t) = false := by
    simp only [decide_eq_false_iff_not, not_and, not_lt]; omega
  have e2 : decide (0 < 1385 + 1296 * t ∧ 1385 + 1296 * t < 615 + 576 * t) = false := by
    simp only [decide_eq_false_iff_not, not_and, not_lt]; omega
  have e3 : decide (0 < 2078 + 1944 * t ∧ 2078 + 1944 * t < 615 + 576 * t) = false := by
    simp only [decide_eq_false_iff_not, not_and, not_lt]; omega
  have e4 : decide (0 < 1039 + 972 * t ∧ 1039 + 972 * t < 615 + 576 * t) = false := by
    simp only [decide_eq_false_iff_not, not_and, not_lt]; omega
  have e5 : decide (0 < 1559 + 1458 * t ∧ 1559 + 1458 * t < 615 + 576 * t) = false := by
    simp only [decide_eq_false_iff_not, not_and, not_lt]; omega
  show (decide _ || drops _ (f + 5) (shortcutStep (615 + 576 * t))) = _
  rw [e0, step1, Bool.false_or]
  show (decide _ || drops _ (f + 4) (shortcutStep (923 + 864 * t))) = _
  rw [e1, step2, Bool.false_or]
  show (decide _ || drops _ (f + 3) (shortcutStep (1385 + 1296 * t))) = _
  rw [e2, step3, Bool.false_or]
  show (decide _ || drops _ (f + 2) (shortcutStep (2078 + 1944 * t))) = _
  rw [e3, step4, Bool.false_or]
  show (decide _ || drops _ (f + 1) (shortcutStep (1039 + 972 * t))) = _
  rw [e4, step5, Bool.false_or]
  show (decide _ || drops _ f (shortcutStep (1559 + 1458 * t))) = _
  rw [e5, step6, Bool.false_or]

/-- **The part's statement**: with `n = 615 + 576 t` and `h = Nat.size n`,
`6 ≤ h` and `drops n h n = drops n (h - 6) (2339 + 2187 t)`. -/
theorem row_zero_tail (t : ℕ) :
    6 ≤ Nat.size (615 + 576 * t) ∧
      drops (615 + 576 * t) (Nat.size (615 + 576 * t)) (615 + 576 * t) =
        drops (615 + 576 * t) (Nat.size (615 + 576 * t) - 6) (2339 + 2187 * t) := by
  refine ⟨six_le_size t, ?_⟩
  have h := six_le_size t
  conv_lhs => rw [show Nat.size (615 + 576 * t) = (Nat.size (615 + 576 * t) - 6) + 6 by omega]
  exact drops_tail t _

/-- **Survival at the six-step tail puts `154 + 144 t` in the paper survivor set `S`**,
with the original threshold `n = 615 + 576 t`. -/
theorem sparse_of_tail (t : ℕ)
    (live : drops (615 + 576 * t) (Nat.size (615 + 576 * t) - 6) (2339 + 2187 * t) = false) :
    TriplingMersenneSupport.S (154 + 144 * t) := by
  apply TriplingMersenneSupport.sparse_of_row_zero (154 + 144 * t) (by omega) (by omega)
  have e : 4 * (154 + 144 * t) - 1 = 615 + 576 * t := by omega
  rw [e, (row_zero_tail t).2]
  exact live

end CollatzConjecture.TriplingSparseRowZeroTail
