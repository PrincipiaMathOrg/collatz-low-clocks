import Mathlib

namespace CollatzConjecture.Depth20ThirdChartBuyer

/-- Exact buyer-family arithmetic for the third depth-20 chart part.
The part gives the buyer family
`B(z) = 2690968141973986642 + 2958148142320582656 * z`.
Catalogue helpers, budget receipts, component coalescence and the
path-cover identification are not supplied in the part/thread, so
they are explicit inputs. Proved exactly, uniformly in `z`: the
step factorisation and the residue classes of the family. -/
theorem step_factorisation :
    2958148142320582656 = 2 ^ 36 * 3 ^ 16 := by norm_num

/-- Every buyer in the family is `82 mod 576`, the residual class. -/
theorem buyer_mod_576 (z : ℕ) :
    (2690968141973986642 + 2958148142320582656 * z) % 576 = 82 := by
  have heq : 2690968141973986642 + 2958148142320582656 * z = 82 + 576 * (4671819690927060 + 5135673858195456 * z) := by ring
  rw [heq]; exact Nat.add_mul_mod_self_left _ _ _

/-- Every buyer is `1 mod 9`. -/
theorem buyer_mod_9 (z : ℕ) :
    (2690968141973986642 + 2958148142320582656 * z) % 9 = 1 := by
  have heq : 2690968141973986642 + 2958148142320582656 * z = 1 + 9 * (298996460219331849 + 328683126924509184 * z) := by ring
  rw [heq]; exact Nat.add_mul_mod_self_left _ _ _

/-- Every buyer is even but not divisible by 4 (`2 mod 8` in fact). -/
theorem buyer_mod_8 (z : ℕ) :
    (2690968141973986642 + 2958148142320582656 * z) % 8 = 2 := by
  have heq : 2690968141973986642 + 2958148142320582656 * z = 2 + 8 * (336371017746748330 + 369768517790072832 * z) := by ring
  rw [heq]; exact Nat.add_mul_mod_self_left _ _ _

/-- The family is strictly increasing in `z`. -/
theorem buyer_strictMono :
    StrictMono fun z : ℕ =>
      2690968141973986642 + 2958148142320582656 * z := by
  intro a b hab
  simp only
  apply Nat.add_lt_add_left
  exact mul_lt_mul_of_pos_left hab (by norm_num)

end CollatzConjecture.Depth20ThirdChartBuyer
