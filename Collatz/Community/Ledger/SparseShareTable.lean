import Collatz.Community.Ledger.TriplingPaperPackedTable

/-!
# Four row bounds on the original request table

Every one of the 18,822 physical request rays of the one-family certificate has a
positive source base, a positive source stride, a source base at most 13276179271,
and a source stride at most 128/27 times its parent stride. The check runs in the
kernel on the nineteen verified packed groups of `TriplingPaperPackedTable`.

These four bounds are what turns the sparse parents `c ≤ X` into live sources
`n ≤ 5 * X`, at most 18,822 parents for one source (part lean-ae00542d3a0a,
note n-9044d722f8).
-/

namespace CollatzConjecture.SparseShare

open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus

/-- The four bounds asked of one request ray. -/
def rowOK (r : RequestRay) : Bool := decide
  (0 < r.sourceBase ∧ 0 < r.sourceStride ∧ 27 * r.sourceStride ≤ 128 * r.parentStride ∧
    r.sourceBase ≤ 13276179271)

private def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
private def groupOK (xs : List PackedChunk) := (xs.flatMap readChunk).all rowOK

private theorem groups_ok (xss : List (List PackedChunk)) :
    (xss.flatten.flatMap readChunk).all rowOK = xss.all groupOK := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.flatMap_append, List.all_append, List.all_cons, ih, groupOK]

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
private theorem ok00 : groupOK numericGroup00 = true := by decide +kernel
private theorem ok01 : groupOK numericGroup01 = true := by decide +kernel
private theorem ok02 : groupOK numericGroup02 = true := by decide +kernel
private theorem ok03 : groupOK numericGroup03 = true := by decide +kernel
private theorem ok04 : groupOK numericGroup04 = true := by decide +kernel
private theorem ok05 : groupOK numericGroup05 = true := by decide +kernel
private theorem ok06 : groupOK numericGroup06 = true := by decide +kernel
private theorem ok07 : groupOK numericGroup07 = true := by decide +kernel
private theorem ok08 : groupOK numericGroup08 = true := by decide +kernel
private theorem ok09 : groupOK numericGroup09 = true := by decide +kernel
private theorem ok10 : groupOK numericGroup10 = true := by decide +kernel
private theorem ok11 : groupOK numericGroup11 = true := by decide +kernel
private theorem ok12 : groupOK numericGroup12 = true := by decide +kernel
private theorem ok13 : groupOK numericGroup13 = true := by decide +kernel
private theorem ok14 : groupOK numericGroup14 = true := by decide +kernel
private theorem ok15 : groupOK numericGroup15 = true := by decide +kernel
private theorem ok16 : groupOK numericGroup16 = true := by decide +kernel
private theorem ok17 : groupOK numericGroup17 = true := by decide +kernel
private theorem ok18 : groupOK numericGroup18 = true := by decide +kernel

/-- All 18,822 rows of the original table pass the four bounds. -/
theorem paper_rows_ok_all : paperRequests.all rowOK = true := by
  rw [original_numeric_rows, List.all_append]
  change (initialRequests.all rowOK &&
    (verifiedPackedGroups.flatten.flatMap readChunk).all rowOK) = true
  rw [groups_ok]
  have init : initialRequests.all rowOK = true := by decide
  have grp : verifiedPackedGroups.all groupOK = true := by
    delta verifiedPackedGroups
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ok00, ok01, ok02, ok03, ok04, ok05, ok06, ok07, ok08, ok09, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18]
  exact Bool.and_eq_true_iff.mpr ⟨init, grp⟩

/-- The four bounds, for a row of the original table. -/
theorem paper_row_bounds {r : RequestRay} (hr : r ∈ paperRequests) :
    0 < r.sourceBase ∧ 0 < r.sourceStride ∧ 27 * r.sourceStride ≤ 128 * r.parentStride ∧
      r.sourceBase ≤ 13276179271 :=
  of_decide_eq_true ((List.all_eq_true.mp paper_rows_ok_all) r hr)

#print axioms paper_rows_ok_all
#print axioms paper_row_bounds

end CollatzConjecture.SparseShare
