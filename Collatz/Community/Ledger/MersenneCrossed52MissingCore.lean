import Collatz.Community.Ledger.MersenneCrossed52CrtCore

/- Crossed 52 percent Mersenne table, missing-count
   slice (lean-e357e8803121), deepening the count and CRT
   cores: each of the 132 remaining ternary classes misses
   exactly 948272921 of its 2^30 equal classes, the missing
   total decomposes as 132 * 948272921, and covered beats
   missing by exactly 10575212088. NOT established:
   certificates, Q(c(9s)) filtering, B(9s)
   identification, cofactor paths, floor quotient
   identification. Collatz is not proved. -/

namespace MersenneCrossed52MissingCore

/-- Per-remaining-class missing count, exact. -/
theorem per_class_missing :
    2 ^ 30 - 125468903 = 948272921 := by norm_num

/-- Missing total decomposition, exact. -/
theorem missing_decomp :
    132 * 948272921 = 125172025572 := by norm_num

/-- Covered exceeds missing by an exact margin. -/
theorem covered_margin :
    135747237660 - 125172025572 = 10575212088 := by
    norm_num

/-- Remaining classes are the majority of ternary classes
    but hold the minority of equal classes. -/
theorem remaining_majority_minority :
    111 < 132 ∧
    125172025572 < 135747237660 := by
  constructor <;> norm_num

/-- Package: missing decomposition and margin. -/
theorem missing_package :
    132 * 948272921 = 125172025572 ∧
    135747237660 - 125172025572 = 10575212088 ∧
    111 < 132 :=
  ⟨missing_decomp, covered_margin, by norm_num⟩

end MersenneCrossed52MissingCore
