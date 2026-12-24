import Mathlib

namespace CollatzConjecture.InverseWordSliceCounts

/-- Correction: compositions of 28 into 14 positive parts total
C(27,13)=20058300, NOT 20058300 per h1-parity side.
Exact parity counts by h1: even 6903352, odd 13154948
(remaining 13 parts: C(27-h1,12)). Pair compatibility count
51112682 and m=5 count 20 remain explicit hypotheses. -/
theorem total_count : Nat.choose 27 13 = 20058300 := by decide

theorem even_count :
    Nat.choose 25 12 + Nat.choose 23 12 + Nat.choose 21 12 +
    Nat.choose 19 12 + Nat.choose 17 12 + Nat.choose 15 12 +
    Nat.choose 13 12 = 6903352 := by decide

theorem odd_count :
    Nat.choose 26 12 + Nat.choose 24 12 + Nat.choose 22 12 +
    Nat.choose 20 12 + Nat.choose 18 12 + Nat.choose 16 12 +
    Nat.choose 14 12 + Nat.choose 12 12 = 13154948 := by decide

theorem parity_sum : 6903352 + 13154948 = 20058300 := by norm_num

theorem per_side_false : 6903352 ≠ 20058300 ∧ 13154948 ≠ 20058300 := by
  norm_num

theorem pairs_of_enumeration {enumeration pairs : Prop}
    (h : enumeration → pairs) (he : enumeration) : pairs := h he

end CollatzConjecture.InverseWordSliceCounts
