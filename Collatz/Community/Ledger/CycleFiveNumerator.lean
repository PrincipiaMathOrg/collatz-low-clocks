import Collatz.Ledger.CycleFormula

/-! The numerator modulo five expressed using only the prefix sums and their indices. -/

namespace CollatzConjecture.CycleFive

def prefixSum (w : List ℕ) : ZMod 5 :=
  ∑ i ∈ Finset.range w.length, (2 : ZMod 5) ^ ((w.take i).sum + i)

theorem prefixSum_cons (a : ℕ) (w : List ℕ) :
    prefixSum (a :: w) = 1 + 2 ^ (a + 1) * prefixSum w := by
  unfold prefixSum
  rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [List.take_succ_cons, List.sum_cons, ← pow_add]
  congr 1
  omega

theorem numerator_collapse (w : List ℕ) :
    (2 : ZMod 5) ^ (w.length - 1) * (wordNumerator w : ZMod 5) = prefixSum w := by
  induction w with
  | nil => simp [prefixSum, wordNumerator]
  | cons a w ih =>
    have h : (2 : ZMod 5) ^ w.length * (wordNumerator w : ZMod 5) = 2 * prefixSum w := by
      cases w with
      | nil => simp [prefixSum, wordNumerator]
      | cons b v =>
        rw [← ih, List.length_cons, Nat.add_sub_cancel, pow_succ]
        ring
    rw [prefixSum_cons, List.length_cons, Nat.add_sub_cancel, wordNumerator]
    push_cast
    rw [mul_add, ← mul_pow, show (2 : ZMod 5) * 3 = 1 by decide, one_pow,
        mul_left_comm, h, pow_succ, mul_assoc]

#print axioms prefixSum_cons
#print axioms numerator_collapse

end CollatzConjecture.CycleFive
