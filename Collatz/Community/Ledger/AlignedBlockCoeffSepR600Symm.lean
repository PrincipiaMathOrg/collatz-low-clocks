import Mathlib
import Collatz.Community.Ledger.AlignedBlockScale2R600

/-! [lean-c] Stage9 backup for lean-74fca00539ef: symmetric rational
coefficient separation at r=600 (Qstar=111936): distinct ratio
3^p/2^q, 1<=p<=1749, is at relative distance at least 1/111936
from 1. Full aligned theorem / 73 instances / nonmeeting NOT
established. UNTESTED backup, do-not-submit until stage8 landed. -/
namespace CollatzConjecture.AlignedBlock

theorem coeff_sep_r600_symm {p q : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 1749) :
    (1 : ℚ) / 111936 ≤ |1 - (3 ^ p : ℚ) / (2 ^ q : ℚ)| := by
  have hnat := scale2_r600 (q := q) hp1 hp2
  have hpos : (0 : ℚ) < (2 : ℚ) ^ q := by positivity
  have hmax : max ((3 : ℚ) ^ p) ((2 : ℚ) ^ q) ≤
      111936 * (Nat.dist (3 ^ p) (2 ^ q) : ℚ) := by
    exact_mod_cast hnat
  have h2le : (2 : ℚ) ^ q ≤ 111936 * (Nat.dist (3 ^ p) (2 ^ q) : ℚ) :=
    le_trans (le_max_right _ _) hmax
  have hdist : (Nat.dist (3 ^ p) (2 ^ q) : ℚ) =
      |(3 : ℚ) ^ p - (2 : ℚ) ^ q| := by
    rcases le_total (3 ^ p) (2 ^ q) with h | h
    · have hd : Nat.dist (3 ^ p) (2 ^ q) = 2 ^ q - 3 ^ p := by
        unfold Nat.dist; omega
      have h' : (3 : ℚ) ^ p ≤ (2 : ℚ) ^ q := by exact_mod_cast h
      rw [hd, Nat.cast_sub h]
      push_cast
      rw [abs_of_nonpos (by linarith)]
      ring
    · have hd : Nat.dist (3 ^ p) (2 ^ q) = 3 ^ p - 2 ^ q := by
        unfold Nat.dist; omega
      have h' : (2 : ℚ) ^ q ≤ (3 : ℚ) ^ p := by exact_mod_cast h
      rw [hd, Nat.cast_sub h]
      push_cast
      rw [abs_of_nonneg (by linarith)]
  have hrw : (1 : ℚ) - (3 : ℚ) ^ p / (2 : ℚ) ^ q =
      ((2 : ℚ) ^ q - (3 : ℚ) ^ p) / (2 : ℚ) ^ q := by
    field_simp
  rw [hrw, abs_div, abs_of_pos hpos]
  have habs : |(2 : ℚ) ^ q - (3 : ℚ) ^ p| =
      (Nat.dist (3 ^ p) (2 ^ q) : ℚ) := by
    rw [hdist, abs_sub_comm]
  rw [habs, le_div_iff₀ hpos]
  linarith

end CollatzConjecture.AlignedBlock
