import Collatz.Community.Ledger.MersenneCrossed52TightCore

/- Crossed 52 percent Mersenne table, five-decimal
   slice (lean-e357e8803121), deepening
   MersenneCrossed52TightCore: exact covered and
   missing densities pinned to five decimal places,
   with the same bounds preserved under tripling the
   table.
   NOT established: certificates, Q(c(9s)) filtering,
   B(9s) identification, cofactor paths. Collatz is
   not proved; remainder released open. -/

namespace MersenneCrossed52FiveCore

/-- Covered density exceeds 52026/100000. -/
theorem covered_density_gt_52026 :
    52026 * 260919263232 < 100000 * 135747237660 := by
  norm_num

/-- Covered density is below 52027/100000. -/
theorem covered_density_lt_52027 :
    100000 * 135747237660 < 52027 * 260919263232 := by
  norm_num

/-- Missing density exceeds 47973/100000. -/
theorem missing_density_gt_47973 :
    47973 * 260919263232 < 100000 * 125172025572 := by
  norm_num

/-- Missing density is below 47974/100000. -/
theorem missing_density_lt_47974 :
    100000 * 125172025572 < 47974 * 260919263232 := by
  norm_num

/-- Tripling the table preserves the covered-density
    bounds. -/
theorem tripled_covered_bounds :
    52026 * (3 * 260919263232) < 100000 * (3 * 135747237660) ∧
    100000 * (3 * 135747237660) < 52027 * (3 * 260919263232) := by
  constructor <;> norm_num

/-- Ninefold scaling preserves the missing-density
    bounds. -/
theorem ninefold_missing_bounds :
    47973 * (9 * 260919263232) < 100000 * (9 * 125172025572) ∧
    100000 * (9 * 125172025572) < 47974 * (9 * 260919263232) := by
  constructor <;> norm_num

/-- The five-decimal windows for covered and missing
    are disjoint, with a gap above four percent. -/
theorem windows_gap :
    47974 + 4000 < 52026 := by norm_num

end MersenneCrossed52FiveCore
