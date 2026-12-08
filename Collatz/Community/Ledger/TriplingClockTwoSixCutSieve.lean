import Mathlib
namespace CollatzConjecture.TriplingClockTwoSixCutSieve

/-- Remaining two binary residues in the depth-ten relay tariffs. In an
integral signed upper component the input of G or R has magnitude below 243. -/
theorem integral {n : ℕ} (hn : n < 243) :
    n%16384≠15808 ∧ n%16384≠11201 ∧ n%16384≠12004 ∧ n%16384≠9733 := by omega

theorem residues : 442368=16384*27 ∧ 262720%27=10 ∧ 262720%16384=576 ∧
    20764%27=1 ∧ 20764%16384=4380 ∧ (16384-576)%16384=15808 ∧
    (16384*4+1-9*576)%16384=11201 ∧ (16384-4380)%16384=12004 ∧
    (16384*4+1-9*4380)%16384=9733 := by decide +kernel

theorem fifth_trit {t : ℕ} (pos : 0 < t) (cap : t ≤ 27) (mark : t%27=10) : t=10 := by omega
theorem sixth_trit {t : ℕ} (pos : 0 < t) (cap : t ≤ 13) (mark : t%27=1) : t=1 := by omega

/-- After the binary valuation has forced slope 2*3^b, the only slope in the
fifth price window is two. -/
theorem fifth_slope (b : ℤ) (lo : (89/81:ℚ) < 2*(3:ℚ)^b) (hi : 2*(3:ℚ)^b ≤ 3) : b=0 := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · have p : (3:ℚ)^b ≤ 3^(-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (show b ≤ -1 by omega)
    norm_num at p;linarith
  · have p : (3:ℚ)^(1:ℤ) ≤ 3^b := zpow_le_zpow_right₀ (by norm_num) (show 1 ≤ b by omega)
    norm_num at p;linarith

theorem sixth_slope (b : ℤ) (lo : (8/81:ℚ) < (3:ℚ)^b) (hi : (3:ℚ)^b ≤ 3/2) :
    b = -2 ∨ b = -1 ∨ b=0 := by
  by_contra ne
  by_cases h : b ≤ -3
  · have p : (3:ℚ)^b ≤ 3^(-3:ℤ) := zpow_le_zpow_right₀ (by norm_num) h
    norm_num at p;linarith
  · have p : (3:ℚ)^(1:ℤ) ≤ 3^b := zpow_le_zpow_right₀ (by norm_num) (show 1 ≤ b by omega)
    norm_num at p;linarith

theorem fifth_binary (x : ℤ) (c : x=10-9*2) : x%16384≠576 := by omega
theorem sixth_binary (x : ℤ) (c : x=0 ∨ x= -2 ∨ x= -8) : x%16384≠4380 := by omega

#print axioms fifth_slope
#print axioms sixth_slope
end CollatzConjecture.TriplingClockTwoSixCutSieve
