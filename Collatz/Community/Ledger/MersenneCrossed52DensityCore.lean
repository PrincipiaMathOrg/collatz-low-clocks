import Collatz.Community.Ledger.MersenneCrossed52FiberCore

/- Crossed 52 percent Mersenne table, density slice
   (lean-e357e8803121), deepening
   MersenneCrossed52FiberCore: exact cross-multiplied
   density bounds 52% < covered density < 52.1%,
   covered-minus-missing margin, and cofinal address
   residues.
   NOT established: certificates, Q(c(9s)) filtering
   at original B(9s), cofactor paths, paid-source
   preservation. Collatz is not proved; remainder
   released open. -/

namespace MersenneCrossed52DensityCore

/-- Covered density exceeds 52 percent, cross-multiplied:
    52 * total < 100 * covered. -/
theorem covered_density_gt_52 :
    52 * (243 * 2 ^ 30)
      < 100 * (111 * 2 ^ 30 + 132 * (3829 * 32768 + 231)) := by
  norm_num

/-- Covered density is below 52.1 percent,
    cross-multiplied: 1000 * covered < 521 * total. -/
theorem covered_density_lt_521 :
    1000 * (111 * 2 ^ 30 + 132 * (3829 * 32768 + 231))
      < 521 * (243 * 2 ^ 30) := by
  norm_num

/-- Covered exceeds missing, with exact margin. -/
theorem covered_sub_missing :
    (111 * 2 ^ 30 + 132 * (3829 * 32768 + 231))
      - 125172025572 = 10575212088 := by
  norm_num

/-- Missing density is below 48 percent,
    cross-multiplied. -/
theorem missing_density_lt_48 :
    100 * 125172025572 < 48 * (243 * 2 ^ 30) := by
  norm_num

/-- Cofinal addresses 3 + 3^5 * q are 3 mod 9. -/
theorem cofinal_mod_nine (q : ℕ) : (3 + 3 ^ 5 * q) % 9 = 3 := by
  have h : 3 ^ 5 * q = 9 * (27 * q) := by ring
  rw [h]
  omega

/-- Cofinal addresses 3 + 3^5 * q are 3 mod 243. -/
theorem cofinal_mod_243 (q : ℕ) : (3 + 3 ^ 5 * q) % 243 = 3 := by
  have h : 3 ^ 5 * q = 243 * q := by ring
  rw [h]
  omega

/-- Partial fibers cover less than one eighth of their
    rows each: 8 * covered-per-partial < 2^30. -/
theorem partial_covered_lt_eighth :
    8 * 125468903 < 2 ^ 30 := by
  norm_num

end MersenneCrossed52DensityCore
