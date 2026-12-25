import Mathlib

namespace CollatzConjecture.Contact43ClassBuyer

/-- Exact buyer-family arithmetic for the 43-class contact part:
`B(t) = 19978949783314 + 21134460321792 * t`. Gate coefficients,
the five contacts and 43-class transport are in a note not supplied
in the part/thread, so they are explicit inputs. Proved exactly,
uniformly in `t`: step factorisation and residue classes. -/
theorem step_factorisation : 21134460321792 = 2 ^ 30 * 3 ^ 9 := by
  norm_num

theorem buyer_mod_576 (t : ℕ) :
    (19978949783314 + 21134460321792 * t) % 576 = 82 := by
  have heq : 19978949783314 + 21134460321792 * t = 82 + 576 * (34685676707 + 36691771392 * t) := by ring
  rw [heq]; exact Nat.add_mul_mod_self_left _ _ _

theorem buyer_mod_9 (t : ℕ) :
    (19978949783314 + 21134460321792 * t) % 9 = 1 := by
  have heq : 19978949783314 + 21134460321792 * t = 1 + 9 * (2219883309257 + 2348273369088 * t) := by ring
  rw [heq]; exact Nat.add_mul_mod_self_left _ _ _

theorem buyer_mod_8 (t : ℕ) :
    (19978949783314 + 21134460321792 * t) % 8 = 2 := by
  have heq : 19978949783314 + 21134460321792 * t = 2 + 8 * (2497368722914 + 2641807540224 * t) := by ring
  rw [heq]; exact Nat.add_mul_mod_self_left _ _ _

theorem buyer_strictMono :
    StrictMono fun t : ℕ =>
      19978949783314 + 21134460321792 * t := by
  intro a b hab
  simp only
  apply Nat.add_lt_add_left
  exact mul_lt_mul_of_pos_left hab (by norm_num)

end CollatzConjecture.Contact43ClassBuyer
