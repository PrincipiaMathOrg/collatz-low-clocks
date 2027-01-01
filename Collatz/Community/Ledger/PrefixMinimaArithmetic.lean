import Mathlib.Tactic

namespace PrefixMinimaArithmetic

/-- Depth15/16 minima replay ratio 128/27 in integer form:
    27 * depth16min < 128 * depth15min is false in general; the
    ratio statement is 128/27 > 4, i.e. each extra depth multiplies
    the extremal scale by more than 4. -/
theorem ratio_gt_four : (4 : ℚ) < 128 / 27 := by norm_num

theorem minima_order : 702014900566534740271 < 5133483960392785288236 := by
  norm_num

/-- Prefix determination arithmetic core: if A ≥ 3K then
    3^(3K) divides 3^A, so reduction mod 3^A determines mod 3^(3K). -/
theorem pow_dvd_pow_of_le (K A : ℕ) (h : 3 * K ≤ A) :
    3 ^ (3 * K) ∣ 3 ^ A := by
  exact pow_dvd_pow 3 h

theorem mod_eq_of_mod_eq (K A r s : ℕ) (h : 3 * K ≤ A)
    (hrs : r % 3 ^ A = s % 3 ^ A) :
    r % 3 ^ (3 * K) = s % 3 ^ (3 * K) := by
  have hdvd : 3 ^ (3 * K) ∣ 3 ^ A := pow_dvd_pow 3 h
  have h1 : r % 3 ^ (3 * K) = (r % 3 ^ A) % 3 ^ (3 * K) := by
    rw [Nat.mod_mod_of_dvd r hdvd]
  have h2 : s % 3 ^ (3 * K) = (s % 3 ^ A) % 3 ^ (3 * K) := by
    rw [Nat.mod_mod_of_dvd s hdvd]
  rw [h1, h2, hrs]

#print axioms mod_eq_of_mod_eq

end PrefixMinimaArithmetic
