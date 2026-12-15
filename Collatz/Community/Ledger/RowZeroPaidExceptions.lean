import Collatz.Community.Ledger.RowZeroBallotAllLength
import Collatz.Community.Ledger.RowZeroLongRoutes
import Collatz.Community.Ledger.RowZeroLongCertificate
import Collatz.Community.Ledger.RowZeroLongBridge
import Collatz.Community.Ledger.RowZeroBankResidual
import Collatz.Community.Ledger.RowZeroBallotLeBand

/-! The shifted-terminal count controls all paid upper exceptions on literal row zero.
The finite window and the two tail estimates use the same terminal and clock factor. -/
namespace CollatzConjecture.RowZeroPaidExceptions

open Function Finset RegistryRowZeroWordCount RowZeroBallotConvolution RowZeroLongRoutes

open private Route from Collatz.Community.Ledger.RowZeroShortRoutes

private theorem certificate_count_eq (n : ℕ) :
    RowZeroLongCertificate.A17c n = RowZeroLongTail.A17 n := by
  rw [RowZeroLongTail.A17_eq_sum]
  delta RowZeroLongCertificate.A17c RowZeroLongCertificate.tA17
  simp only [decide_eq_true_eq]

/-- The short convolution and twice the shifted-terminal count are at most
three quarters of the row-zero denominator at every admissible length. -/
theorem rowZero_paid_bound (L : ℕ) (hL : 16 ≤ L) :
    4 * ((∑ j ∈ range (L - 15), A j * W (L - 16 - j)) +
      2 * RowZeroLongTail.A17 (L - 16)) ≤ 3 * M L := by
  by_cases hwindow : L ≤ 3000
  · simpa only [certificate_count_eq] using RowZeroLongCertificate.finite_window L hL hwindow
  · have hlarge : 3000 < L := by omega
    have hshort := RowZeroBallotAllLength.ballot_inequality L hlarge
    have hlong := RowZeroLongTail.long_tail L hlarge
    omega

open scoped Classical in
/-- The actual row-zero parents with a paid ordinary route to the upper arm
are covered by the short and long classes. -/
theorem paid_upper_card (L : ℕ) (hL : 40 ≤ L) :
    4 * ((rowZeroBand L).filter (fun B => ∃ y j, 0 < y ∧ 196609 * y ≤ B ∧
      j ≤ L + 1 ∧ shortcutStep^[j] y = 9 * B - 1)).card ≤ 3 * M L := by
  let shortParents := (rowZeroBand L).filter (fun B => ∃ y j, 0 < y ∧ 196609 * y ≤ B ∧
    j ≤ L - 16 ∧ shortcutStep^[j] y = 9 * B - 1)
  have hcover : (rowZeroBand L).filter (fun B => ∃ y j, 0 < y ∧ 196609 * y ≤ B ∧
      j ≤ L + 1 ∧ shortcutStep^[j] y = 9 * B - 1) ⊆ shortParents ∪ longParents L := by
    intro B hb
    obtain ⟨hband, y, j, hy, hcost, hj, hlast⟩ := mem_filter.mp hb
    by_cases hs : ∃ i ≤ L - 16, Route B i
    · obtain ⟨i, hi, z, hz, hzcost, hzlast⟩ := hs
      exact mem_union_left _ <| mem_filter.mpr ⟨hband, z, i, hz, hzcost, hi, hzlast⟩
    · exact mem_union_right _ <| mem_filter.mpr ⟨hband, ⟨j, hj, y, hy, hcost, hlast⟩, hs⟩
  have hshort : shortParents.card ≤ ∑ j ∈ range (L - 15), A j * W (L - 16 - j) :=
    RowZeroShortRoutes.short_routes L hL
  have hlong := long_routes_le_twice L hL
  have hcount := (card_le_card hcover).trans (card_union_le shortParents (longParents L))
  have hpaid := rowZero_paid_bound L (by omega)
  rw [RowZeroLongBridge.shiftedSet_card] at hlong
  omega

open scoped Classical in
/-- The literal residual count controls the row-zero band up to the linear
bank term. The upper-route and unpaid bank counts are disjoint. -/
theorem rowZero_card_le_residual (L : ℕ) (hL : 40 ≤ L) :
    (rowZeroBand L).card ≤
      4 * ((rowZeroBand L).filter TriplingFullHorizonResidual.Residual4).card +
      4 * (L - 16) := by
  have hsplit := RowZeroBankResidual.exceptions_le_bound L hL
  have hpaid : 4 * ((rowZeroBand L).filter (fun B => RowZeroBankResidual.Paid L B)).card ≤
      3 * M L := paid_upper_card L hL
  have hdenominator := RowZeroBallotLeBand.M_le_rowZero L (by omega)
  omega

end CollatzConjecture.RowZeroPaidExceptions

#print axioms CollatzConjecture.RowZeroPaidExceptions.rowZero_paid_bound
#print axioms CollatzConjecture.RowZeroPaidExceptions.paid_upper_card
#print axioms CollatzConjecture.RowZeroPaidExceptions.rowZero_card_le_residual
