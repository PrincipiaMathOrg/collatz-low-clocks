import Mathlib.Tactic

namespace BallCatalogue

theorem measure_lt_one : (30007 : ℚ) / 177147 < 1 := by norm_num
theorem covered_lt : (26741 : ℚ) / 177147 < 30007 / 177147 := by norm_num
theorem disjoint_mod : 253013 % 177147 = 75866 := by norm_num
theorem denom : 177147 = 3 ^ 11 := by norm_num

/-- Counting core: if covered residues < total residues then an
    uncovered residue exists (pigeonhole in arithmetic form). -/
theorem uncovered_exists (covered total : ℕ) (h : covered < total) :
    0 < total - covered := by omega

#print axioms measure_lt_one

end BallCatalogue
