import Collatz.Community.Ledger.HeightOneInverseWordTail

/-!
# The affine value of a reverse word

On a rational shifted head `x`, an even reverse step `E` sends `x` to `2 x - 1` and an odd reverse
step `O` sends `x` to `2 x / 3`.  A word is read from the left, `false` for `E` and `true` for `O`.

`reverseHead_affine`: for every word `w` and every rational `x`,
`3 ^ odds w * reverseHead w x = 2 ^ w.length * (x - weight w)`,
where `odds` and `weight` are those of `HeightOneInverseWordTail`.  So the head reached after `w`
is the affine image of the start with slope `2 ^ length / 3 ^ odds` and the weight as its fixed
offset; in particular it is positive exactly when `x` exceeds the weight.
-/

namespace CollatzConjecture.HeightOneInverseWordAffine

open CollatzConjecture.HeightOneInverseWordTail

/-- One reverse step on a shifted head: `E` (`false`) is `x ↦ 2 x - 1`, `O` (`true`) is
`x ↦ 2 x / 3`. -/
def reverseStep (b : Bool) (x : ℚ) : ℚ := if b then 2 * x / 3 else 2 * x - 1

/-- The head reached by applying the steps of a word from left to right. -/
def reverseHead : List Bool → ℚ → ℚ
  | [], x => x
  | b :: w, x => reverseHead w (reverseStep b x)

@[simp] theorem reverseHead_nil (x : ℚ) : reverseHead [] x = x := rfl
@[simp] theorem reverseHead_cons_false (w : List Bool) (x : ℚ) :
    reverseHead (false :: w) x = reverseHead w (2 * x - 1) := rfl
@[simp] theorem reverseHead_cons_true (w : List Bool) (x : ℚ) :
    reverseHead (true :: w) x = reverseHead w (2 * x / 3) := rfl

/-- The exact affine value of a reverse word. -/
theorem reverseHead_affine (w : List Bool) (x : ℚ) :
    (3 : ℚ) ^ odds w * reverseHead w x = 2 ^ w.length * (x - weight w) := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    cases b
    · rw [reverseHead_cons_false, odds_cons_false, ih, weight_cons_false, List.length_cons, pow_succ]
      ring
    · rw [reverseHead_cons_true, odds_cons_true, pow_succ, mul_assoc, mul_left_comm, ih,
        weight_cons_true, List.length_cons, pow_succ]
      ring

/-- The head itself: slope `2 ^ length / 3 ^ odds`, offset the weight. -/
theorem reverseHead_eq (w : List Bool) (x : ℚ) :
    reverseHead w x = 2 ^ w.length * (x - weight w) / 3 ^ odds w := by
  rw [← reverseHead_affine, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]

/-- A reverse word keeps the head positive exactly when the start exceeds the weight. -/
theorem reverseHead_pos_iff (w : List Bool) (x : ℚ) : 0 < reverseHead w x ↔ weight w < x := by
  have key := reverseHead_affine w x
  have three : (0 : ℚ) < 3 ^ odds w := by positivity
  have two : (0 : ℚ) < 2 ^ w.length := by positivity
  constructor
  · intro pos
    have : 0 < (2 : ℚ) ^ w.length * (x - weight w) := key ▸ mul_pos three pos
    linarith [(mul_pos_iff_of_pos_left two).mp this]
  · intro above
    have : 0 < (3 : ℚ) ^ odds w * reverseHead w x := key ▸ mul_pos two (by linarith)
    exact (mul_pos_iff_of_pos_left three).mp this

/-- Controls: `EOE` from 5 gives 11, `OEE` from 9 gives 21. -/
example : reverseHead [false, true, false] 5 = 11 := by norm_num [reverseHead, reverseStep]
example : reverseHead [true, false, false] 9 = 21 := by norm_num [reverseHead, reverseStep]

#print axioms reverseHead_affine
#print axioms reverseHead_eq
#print axioms reverseHead_pos_iff

end CollatzConjecture.HeightOneInverseWordAffine
