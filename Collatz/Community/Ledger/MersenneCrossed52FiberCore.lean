import Collatz.Community.Ledger.MersenneCrossed52RowCore

/- Crossed 52 percent Mersenne table, fiber/complement
   arithmetic slice (lean-e357e8803121), deepening
   MersenneCrossed52Core and MersenneCrossed52RowCore.
   NOT established: certificates, Q(c(9s)) filtering at
   original B(9s), cofactor paths, paid-source preservation.
   Collatz is not proved; remainder released open. -/

namespace MersenneCrossed52FiberCore

open MersenneCrossed52Core

/-- Covered count: 111 full ternary fibers plus 132 fibers
    with 3829 full 2^15 blocks and 231 cert rows each. -/
theorem covered_count :
    111 * 2 ^ 30 + 132 * (3829 * 32768 + 231) = 135747237660 := by
  norm_num

/-- Missing count against the full 243 * 2^30 cylinder. -/
theorem missing_count :
    243 * 2 ^ 30 - (111 * 2 ^ 30 + 132 * (3829 * 32768 + 231))
      = 125172025572 := by
  norm_num

/-- Covered plus missing is the full cylinder. -/
theorem covered_add_missing :
    (111 * 2 ^ 30 + 132 * (3829 * 32768 + 231)) + 125172025572
      = 243 * 2 ^ 30 := by
  norm_num

/-- Missing ternary fibers: 243 - 111 = 132, matching the
    number of partially covered fibers. -/
theorem missing_fibers : 243 - 111 = 132 := by norm_num

/-- Missing 2^15 blocks per partial fiber. -/
theorem missing_blocks : 32768 - 3829 = 28939 := by norm_num

/-- Covered rows per partial fiber. -/
theorem covered_per_partial : 3829 * 32768 + 231 = 125468903 := by
  norm_num

/-- Missing rows per partial fiber. -/
theorem missing_per_partial : 2 ^ 30 - 125468903 = 948272921 := by
  norm_num

/-- Total cert rows across the 132 partial fibers. -/
theorem cert_rows_total : 132 * 231 = 30492 := by norm_num

/-- The cofinal address map is injective in q: distinct
    parameters give distinct addresses 3 + 3^5 * q. -/
theorem cofinal_injective :
    Function.Injective (fun q : ℕ => 3 + 3 ^ 5 * q) := by
  intro q₁ q₂ h
  simp only [] at h
  have : 3 ^ 5 * q₁ = 3 ^ 5 * q₂ := Nat.add_left_cancel h
  exact Nat.mul_left_cancel (by norm_num) this

/-- Cofinal addresses are unbounded: above any bound there
    is an address 3 + 3^5 * q. -/
theorem cofinal_unbounded (B : ℕ) :
    ∃ q : ℕ, B < 3 + 3 ^ 5 * q :=
  ⟨B + 1, by nlinarith [Nat.zero_le B]⟩

/-- Covered density exceeds one half of the cylinder:
    2 * covered > total. -/
theorem covered_gt_half :
    243 * 2 ^ 30 < 2 * (111 * 2 ^ 30 + 132 * (3829 * 32768 + 231)) := by
  norm_num

end MersenneCrossed52FiberCore
