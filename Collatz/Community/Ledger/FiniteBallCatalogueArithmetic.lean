import Mathlib.Tactic

namespace FiniteBallCatalogueArithmetic

theorem exists_uncovered {D : ℕ} (covered : Finset (ZMod (3 ^ D)))
    (h : covered.card < 3 ^ D) : ∃ r, r ∉ covered := by
  by_contra hcon
  push Not at hcon
  have : covered = Finset.univ := Finset.eq_univ_of_forall hcon
  rw [this] at h
  simp at h

theorem scope_b_measure :
    (30007 : ℚ) / 177147 < 1 ∧
    (26741 : ℚ) / 177147 < 30007 / 177147 ∧
    177147 = 3 ^ 11 := by norm_num

theorem c111_disjoint_arith : 253013 % 177147 = 75866 := by norm_num

end FiniteBallCatalogueArithmetic
