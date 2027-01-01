import Mathlib
import Collatz.Community.Ledger.OrbitMinRecord

/-!
# Gap bound at every time for an orbit minimum

`T = shortcutStep`, `J = oddCount t a`. If `a ≤ T^s a` for all `s` (a least escaper, or the
minimum of a cycle), then for **every** `t`:
`2·a·(2^t - 3^J) + 2^t ≤ 3^J · 2^t`, i.e. `2^t/3^J - 1 ≤ 2^(t-1)/a` (when `3^J < 2^t`).
No size hypothesis on `t`; `OrbitMinRecord.cycle_size` is the case `T^p a = a`.
-/

namespace CollatzConjecture.OrbitMinGap

open Function CollatzConjecture.SignedPrefixGate

theorem min_gap {a : ℕ} (hge : ∀ s, a ≤ shortcutStep^[s] a) (t : ℕ) :
    2 * a * (2 ^ t - 3 ^ (oddCount t a)) + 2 ^ t ≤ 3 ^ (oddCount t a) * 2 ^ t := by
  have U := LeastEscaperRecord.upper t a
  have hg := hge t
  have hG : 1 ≤ 3 ^ (oddCount t a) := Nat.one_le_pow _ _ (by norm_num)
  generalize shortcutStep^[t] a = Z at U hg
  generalize 3 ^ (oddCount t a) = G at U hG ⊢
  generalize 2 ^ t = A at U ⊢
  have h1 : 2 * A * a ≤ 2 * A * Z := Nat.mul_le_mul_left (2 * A) hg
  rcases le_or_gt G A with h | h
  · obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    nlinarith
  · have : A - G = 0 := by omega
    rw [this, mul_zero, zero_add]
    nlinarith

/-- The least-escaper form. -/
theorem least_gap {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a : ℕ}
    (ha : 0 < a) (hna : ¬ P a) (hmin : ∀ y, 0 < y → y < a → P y) (t : ℕ) :
    2 * a * (2 ^ t - 3 ^ (oddCount t a)) + 2 ^ t ≤ 3 ^ (oddCount t a) * 2 ^ t :=
  min_gap (LeastEscaperRecord.least_ge inv ha hna hmin) t

end CollatzConjecture.OrbitMinGap
