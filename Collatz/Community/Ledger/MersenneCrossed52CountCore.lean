import Collatz.Community.Ledger.MersenneCrossed52SevenCore

/- Crossed 52 percent Mersenne table, count-identity
   slice (lean-e357e8803121), deepening
   MersenneCrossed52SevenCore: the covered count
   decomposes exactly as 111 * 2^30 + 132 * (3829 *
   32768 + 231), the ternary classes partition as
   111 + 132 = 243, and covered plus missing exhausts
   the 260919263232 equal classes with covered
   strictly more than half. NOT established:
   certificates, Q(c(9s)) filtering, B(9s)
   identification, cofactor paths. Collatz is not
   proved; remainder released open. -/

namespace MersenneCrossed52CountCore

/-- Covered count decomposition, exact. -/
theorem covered_count_decomp :
    111 * 2 ^ 30 + 132 * (3829 * 32768 + 231) =
      135747237660 := by
  norm_num

/-- Per-remaining-class covered count, exact. -/
theorem per_class_count :
    3829 * 32768 + 231 = 125468903 := by
  norm_num

/-- Ternary classes partition: 111 covered + 132 remaining. -/
theorem ternary_partition : 111 + 132 = 243 := by norm_num

/-- Covered plus missing exhausts all equal classes. -/
theorem covered_add_missing :
    135747237660 + 125172025572 = 260919263232 := by
  norm_num

/-- Covered is strictly more than half of all classes. -/
theorem covered_gt_half :
    260919263232 < 2 * 135747237660 := by norm_num

/-- Missing is strictly less than half of all classes. -/
theorem missing_lt_half :
    2 * 125172025572 < 260919263232 := by norm_num

/-- Package: decomposition, partition, exhaustion, majority. -/
theorem count_package :
    111 * 2 ^ 30 + 132 * (3829 * 32768 + 231) =
        135747237660 ∧
    111 + 132 = 243 ∧
    135747237660 + 125172025572 = 260919263232 ∧
    260919263232 < 2 * 135747237660 :=
  ⟨covered_count_decomp, ternary_partition,
    covered_add_missing, covered_gt_half⟩

end MersenneCrossed52CountCore
