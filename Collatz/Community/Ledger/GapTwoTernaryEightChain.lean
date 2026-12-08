import Collatz.Ledger.GapTwoInverseSwap

/-! Three smaller gap-two comparisons connect the ends of the gap at
every base congruent to 3665 modulo 6561. -/

namespace CollatzConjecture.GapTwoTernaryEightChain

open Function

private theorem affine (h a d b s r : ℕ) (hit : shortcutStep^[h] a = b)
    (slope : shortcutSlope h a = s) :
    shortcutStep^[h] (a + 2 ^ h * (d * r)) = b + (s * d) * r := by
  rw [shortcutIterate_add_pow, hit, slope, Nat.mul_assoc]

private theorem label {P : ℕ → Prop} (hp : ∀ i, P i ↔ P (shortcutStep i))
    {h a b : ℕ} (hit : shortcutStep^[h] a = b) : P a ↔ P b := by
  subst b
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Gap agreement at smaller admissible bases gives agreement at 3665 + 6561r. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ i, P i ↔ P (shortcutStep i)) (r : ℕ)
    (below : ∀ q < 3665 + 6561 * r, q % 3 = 2 → (P q ↔ P (9 * q + 2))) :
    P (3665 + 6561 * r) ↔ P (9 * (3665 + 6561 * r) + 2) := by
  have left := below (407 + 729 * r) (by omega) (by omega)
  have middle := below (857 + 1536 * r) (by omega) (by omega)
  have right := below (965 + 1728 * r) (by omega) (by omega)
  rw [show 9 * (407 + 729 * r) + 2 = 3665 + 6561 * r by ring] at left
  rw [show 9 * (857 + 1536 * r) + 2 = 7715 + 13824 * r by ring] at middle
  rw [show 9 * (965 + 1728 * r) + 2 = 8687 + 15552 * r by ring] at right
  have middleLower : shortcutStep^[9] (857 + 1536 * r) = 136 + 243 * r := by
    simpa only [← Nat.mul_assoc, Nat.reducePow, Nat.reduceMul] using
      affine 9 857 3 136 81 r (by decide) (by decide)
  have middleUpper : shortcutStep^[9] (7715 + 13824 * r) = 407 + 729 * r := by
    simpa only [← Nat.mul_assoc, Nat.reducePow, Nat.reduceMul] using
      affine 9 7715 27 407 27 r (by decide) (by decide)
  have rightLower : shortcutStep^[6] (965 + 1728 * r) = 136 + 243 * r := by
    simpa only [← Nat.mul_assoc, Nat.reducePow, Nat.reduceMul] using
      affine 6 965 27 136 9 r (by decide) (by decide)
  have rightUpper : shortcutStep^[6] (8687 + 15552 * r) = 32987 + 59049 * r := by
    simpa only [← Nat.mul_assoc, Nat.reducePow, Nat.reduceMul] using
      affine 6 8687 243 32987 243 r (by decide) (by decide)
  rw [show 9 * (3665 + 6561 * r) + 2 = 32987 + 59049 * r by ring]
  calc
    P (3665 + 6561 * r) ↔ P (407 + 729 * r) := left.symm
    _ ↔ P (7715 + 13824 * r) := (label hp middleUpper).symm
    _ ↔ P (857 + 1536 * r) := middle.symm
    _ ↔ P (136 + 243 * r) := label hp middleLower
    _ ↔ P (965 + 1728 * r) := (label hp rightLower).symm
    _ ↔ P (8687 + 15552 * r) := right
    _ ↔ P (32987 + 59049 * r) := label hp rightUpper

#print axioms agreement

end CollatzConjecture.GapTwoTernaryEightChain
