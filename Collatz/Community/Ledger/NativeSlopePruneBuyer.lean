import Mathlib

namespace CollatzConjecture.NativeSlopePruneBuyer

/-- Exact buyer-family arithmetic for the native slope prune part:
`B(v) = 3262650918149458 + 4874877920083968 * v` with stated slope
`2^22 * 3^19`. Helper/germ/contact/buy/path definitions and the
funded-donor multiplier claim are not supplied in the part/thread,
so they are explicit inputs. Proved exactly, uniformly in `v`. -/
theorem slope_eq : 4874877920083968 = 2 ^ 22 * 3 ^ 19 := by norm_num

theorem buyer_mod_576 (v : ℕ) :
    (3262650918149458 + 4874877920083968 * v) % 576 = 82 := by
  have heq : 3262650918149458 + 4874877920083968 * v = 82 + 576 * (5664324510676 + 8463329722368 * v) := by ring
  rw [heq]; exact Nat.add_mul_mod_self_left _ _ _

theorem buyer_mod_9 (v : ℕ) :
    (3262650918149458 + 4874877920083968 * v) % 9 = 1 := by
  have heq : 3262650918149458 + 4874877920083968 * v = 1 + 9 * (362516768683273 + 541653102231552 * v) := by ring
  rw [heq]; exact Nat.add_mul_mod_self_left _ _ _

theorem buyer_mod_8 (v : ℕ) :
    (3262650918149458 + 4874877920083968 * v) % 8 = 2 := by
  have heq : 3262650918149458 + 4874877920083968 * v = 2 + 8 * (407831364768682 + 609359740010496 * v) := by ring
  rw [heq]; exact Nat.add_mul_mod_self_left _ _ _

theorem buyer_strictMono :
    StrictMono fun v : ℕ =>
      3262650918149458 + 4874877920083968 * v := by
  intro a b hab
  simp only
  apply Nat.add_lt_add_left
  exact mul_lt_mul_of_pos_left hab (by norm_num)

end CollatzConjecture.NativeSlopePruneBuyer
