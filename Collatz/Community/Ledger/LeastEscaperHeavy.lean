import Mathlib
import Collatz.Community.Ledger.LeastEscaperPrefix

/-!
# The least escaper sits in the 60%-heavy residues mod `2^t`

`T = shortcutStep`. If `a` is the least positive start outside a `T`-invariant property, then for
every `t` with `8^t ≤ a`, `a mod 2^t` lies in `ShortWordCollision.heavy t`
(residues with `3t ≤ 5·oddCount t`), a set with `108^t |heavy t|^5 ≤ 3125^t`, i.e. at most
`(0.9796…)^t · 2^t` residues.
-/

namespace CollatzConjecture.LeastEscaperHeavy

open Finset CollatzConjecture.SignedPrefixGate

/-- `2^t ≤ 3^J` forces `3t ≤ 5J`. -/
theorem heavy_of_pow {t J : ℕ} (h : 2 ^ t ≤ 3 ^ J) : 3 * t ≤ 5 * J := by
  by_contra hc
  push_neg at hc
  have h5 : (2 ^ t) ^ 5 ≤ (3 ^ J) ^ 5 := Nat.pow_le_pow_left h 5
  rw [← pow_mul, ← pow_mul] at h5
  have ht : 0 < t := by omega
  have e1 : 3 ^ (J * 5) ≤ 3 ^ (3 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : (3 : ℕ) ^ (3 * t) < 2 ^ (t * 5) := by
    rw [pow_mul, mul_comm t 5, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega

theorem least_mem_heavy {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a : ℕ}
    (ha : 0 < a) (hna : ¬ P a) (hmin : ∀ y, 0 < y → y < a → P y) (t : ℕ) (ht : 8 ^ t ≤ a) :
    a % 2 ^ t ∈ ShortWordCollision.heavy t := by
  unfold ShortWordCollision.heavy
  rw [mem_filter, mem_range, ShortWordCollision.oddCount_mod]
  exact ⟨Nat.mod_lt _ (by positivity),
    heavy_of_pow (LeastEscaperPrefix.least_heavy inv ha hna hmin t ht)⟩

end CollatzConjecture.LeastEscaperHeavy
