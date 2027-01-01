import Mathlib
import Collatz.Community.Ledger.FiniteDifferenceSize

/-!
# Linearity of iterated finite differences

`FiniteDifferenceSize.diff` is additive and commutes with integer scaling; it kills constants
for `r ≥ 1`; and it composes: `diff h (diff h u s) r = diff h u (r + s)`.
-/

namespace CollatzConjecture.FiniteDifferenceLinear

open CollatzConjecture.FiniteDifferenceSize

theorem diff_add (h : ℕ) (u v : ℕ → ℤ) :
    ∀ r i, diff h (fun n => u n + v n) r i = diff h u r i + diff h v r i := by
  intro r
  induction r with
  | zero => intro i; simp [diff]
  | succ r ih => intro i; simp only [diff]; rw [ih, ih]; ring

theorem diff_smul (h : ℕ) (c : ℤ) (u : ℕ → ℤ) :
    ∀ r i, diff h (fun n => c * u n) r i = c * diff h u r i := by
  intro r
  induction r with
  | zero => intro i; simp [diff]
  | succ r ih => intro i; simp only [diff]; rw [ih, ih]; ring

theorem diff_const (h : ℕ) (c : ℤ) : ∀ r i, diff h (fun _ => c) (r + 1) i = 0 := by
  have h0 : ∀ r i, diff h (fun _ => c) r i = if r = 0 then c else 0 := by
    intro r
    induction r with
    | zero => intro i; simp [diff]
    | succ r ih => intro i; simp only [diff]; rw [ih, ih]; simp
  intro r i
  rw [h0]; simp

theorem diff_comp (h : ℕ) (u : ℕ → ℤ) (s : ℕ) :
    ∀ r i, diff h (diff h u s) r i = diff h u (r + s) i := by
  intro r
  induction r with
  | zero => intro i; simp [diff]
  | succ r ih =>
    intro i
    rw [show r + 1 + s = (r + s) + 1 by ring]
    simp only [diff]
    rw [ih, ih]

end CollatzConjecture.FiniteDifferenceLinear
