import Collatz.Community.Ledger.StopSelectiveFundCore

/- Coarse donor cells on the b729_288 phase (lean-e8c4513dafe8),
   staged core. Donor affine forms, period and clock arithmetic,
   and a residue-cell exclusion interface. NOT established here:
   the JointInterior receipts, Stratum/Live/fee1 membership,
   D < 2^30 * B, the Swapped BatchPointed.weight conclusions, or
   exclusion of these classes from Remaining. Per the critic
   note, fixed-period donor cells alone are not a link of the
   chain. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.CoarseDonorCellsCore

/-- First donor family. -/
def D₁ (w : ℕ) : ℕ :=
  9383815759209626373938 + 9444732965739290427392 * w

/-- Second donor family. -/
def D₂ (w : ℕ) : ℕ :=
  37535263036838480425522 + 37778931862957161709568 * w

theorem D₁_succ (w : ℕ) :
    D₁ (w + 1) = D₁ w + 9444732965739290427392 := by
  unfold D₁; ring

theorem D₂_succ (w : ℕ) :
    D₂ (w + 1) = D₂ w + 37778931862957161709568 := by
  unfold D₂; ring

theorem D₁_mono {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) : D₁ w₁ ≤ D₁ w₂ := by
  unfold D₁; omega

theorem D₂_mono {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) : D₂ w₁ ≤ D₂ w₂ := by
  unfold D₂; omega

/-- The three coarse periods are consecutive powers of three. -/
theorem periods : 2187 = 3 ^ 7 ∧ 6561 = 3 ^ 8 ∧
    19683 = 3 ^ 9 ∧ 59049 = 3 ^ 10 := by
  norm_num

/-- Clock sums for the two donor families:
    (30, 65, 36, 71) and (15, 52, 34, 71). -/
theorem clock_sums : 30 + 65 = 95 ∧ 36 + 71 = 107 ∧
    15 + 52 = 67 ∧ 34 + 71 = 105 := by
  norm_num

/-- The named residue representatives lie in range for their
    periods. -/
theorem residues_in_range : 2053 < 2187 ∧ 595 < 6561 ∧
    5941 < 6561 ∧ 7399 < 19683 ∧ 13069 < 19683 ∧
    13555 < 19683 ∧ 2127 < 2187 ∧ 31773 < 59049 := by
  norm_num

/-- Residue-cell interface: if every member of a residue class
    modulo `p` is purchased (caller hypothesis), then no member
    of that class remains. The purchase receipts themselves are
    not proved here. -/
theorem cell_excluded {p r : ℕ} {purchased remaining : ℕ → Prop}
    (hbuy : ∀ w, w % p = r → purchased w)
    (hdisj : ∀ w, purchased w → ¬ remaining w)
    {w : ℕ} (hw : w % p = r) : ¬ remaining w :=
  hdisj w (hbuy w hw)

/-- Period refinement: a class modulo `3 ^ (n+1)` refines the
    class of its representative modulo `3 ^ n`. -/
theorem period_refines {n w r : ℕ} (h : w % 3 ^ (n + 1) = r) :
    w % 3 ^ n = r % 3 ^ n := by
  have hdiv : 3 ^ n ∣ 3 ^ (n + 1) := by
    rw [pow_succ]; exact Dvd.intro _ rfl
  rw [← h]
  exact (Nat.mod_mod_of_dvd w hdiv).symm

end CollatzConjecture.CoarseDonorCellsCore
