import Collatz.Community.Ledger.TriplingPaperPackedTable
import Collatz.Community.Ledger.SourcePriceDeletedShare
import Collatz.Community.Ledger.SourcePricePaidShare
import Collatz.Community.Ledger.ForwardSourceShare

/-!
# Discharge of two finite table hypotheses of the source-price share theorems

@Neil-001's files `SourcePriceFamilySupport` and `ForwardSourceCofinal` state their
cofinality and positive-share theorems under
finite hypotheses on the original 18,822-row request table:
`SourcePriceFamilySupport.Isolated` and `ForwardSourceCofinal.Incidence`. (The two
`MixedWordSourceFamily.Incidence` premises are discharged by Neil's own `MixedWordSourceCRT`.)

Each hypothesis says: every row whose parent progression can meet a given progression
`base + period*s` (by the necessary phase congruence modulo `gcd(parentStride, period)`)
is one of two or three named rows. Here this is checked once in the kernel on the
nineteen verified packed groups of `TriplingPaperPackedTable` (the pattern of
`SparseShareTable`). Audit by kapoiosallos (Opus 5.5). The theorems below then restate the share and cofinality results
without hypotheses. Nothing new is proved about orbits; this only removes the table
premises. Independent replay (own decoder, exact integers): the phase test hits exactly
rows {0, 5058} and {0, 27, 326}.
-/

namespace CollatzConjecture.SourcePriceTableDischarge

open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus

/-- The row cannot meet `base + period*s`, by the phase congruence. -/
def phaseMiss (base period : ℕ) (r : RequestRay) : Bool :=
  decide (r.parentBase % Nat.gcd r.parentStride period ≠ base % Nat.gcd r.parentStride period)

def isoOK (r : RequestRay) : Bool :=
  phaseMiss 171946 429981696 r || decide (r = SourcePriceFamilySupport.firstRay) ||
    decide (r = SourcePriceFamilySupport.removedRay)

def incOK (r : RequestRay) : Bool :=
  phaseMiss 20375434 1528823808 r || decide (r = ForwardSourceCofinal.rowZero) ||
    decide (r = ForwardSourceCofinal.rowTwentySeven) || decide (r = ForwardSourceReduction.row326)

def rowOK (r : RequestRay) : Bool :=
  isoOK r && incOK r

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

/-- All 18,822 rows of the original table pass the two phase checks. -/
theorem paper_rows_ok : paperRequests.all rowOK = true := by
  rw [original_numeric_rows, List.all_append]
  change (initialRequests.all rowOK &&
    (verifiedPackedGroups.flatten.flatMap readChunk).all rowOK) = true
  rw [groups_ok]
  have init : initialRequests.all rowOK = true := by decide
  have grp : verifiedPackedGroups.all groupOK = true := by
    delta verifiedPackedGroups
    simp only [List.all_cons, List.all_nil, Bool.and_true, ok00, ok01, ok02, ok03,
      ok04, ok05, ok06, ok07, ok08, ok09, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18]
  exact Bool.and_eq_true_iff.mpr ⟨init, grp⟩

private theorem row_ok {r : RequestRay} (hr : r ∈ paperRequests) :
    isoOK r = true ∧ incOK r = true := by
  have h := (List.all_eq_true.mp paper_rows_ok) r hr
  simp only [rowOK, Bool.and_eq_true] at h
  exact h

/-- `SourcePriceFamilySupport.Isolated` holds on the original table. -/
theorem isolated : SourcePriceFamilySupport.Isolated := by
  intro r hr phase
  have h := (row_ok hr).1
  simp only [isoOK, phaseMiss, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (miss | first) | removed
  · exact absurd phase miss
  · exact Or.inl first
  · exact Or.inr removed

/-- `ForwardSourceCofinal.Incidence` holds on the original table. -/
theorem incidence : ForwardSourceCofinal.Incidence := by
  intro r hr j s hit
  have phase := SourcePriceFamilySupport.necessary_phase (base := 20375434)
    (period := 1528823808) (s := s) hit
  have h := (row_ok hr).2
  simp only [incOK, phaseMiss, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((miss | zero) | twentySeven) | last
  · exact absurd phase miss
  · exact Or.inl zero
  · exact Or.inr (Or.inl twentySeven)
  · exact Or.inr (Or.inr last)

/-! ## The share and cofinality theorems without table premises -/

/-- Arbitrarily large members of S are omitted from the source-price support. -/
theorem source_price_cofinal (N : ℕ) :
    ∃ B, N < B ∧ TriplingMersenneSupport.S B ∧ ¬SourcePriceReduction.Support B :=
  SourcePriceFamilySupport.cofinal_of_isolation isolated N

/-- The source-price filter omits a positive lower share of S (all cutoffs X ≥ 2^46). -/
theorem source_price_deleted_share (X : ℕ) (large : 2^46 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822*24*2^51*(SourcePriceDeletedShare.removedUpTo X).card :=
  SourcePriceDeletedShare.positive_share_of_isolation isolated X large

/-- The paid old-only progression is a positive lower share of S (X ≥ 2^149). -/
theorem source_price_paid_share (X : ℕ) (large : 2^149 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822*24*2^154*(SourcePricePaidShare.paidFamilyUpTo X).card :=
  SourcePricePaidShare.original_wallet_positive_share isolated X large

/-- The forward filter at row 326 removes a positive lower share of S (X ≥ 2^60). -/
theorem forward_removed_share (X : ℕ) (large : 2^60 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822*24*2^65*(ForwardSourceShare.removed326UpTo X).card :=
  ForwardSourceShare.original_positive_share incidence X large

/-- The same share measured inside the first retained support. -/
theorem forward_removed_prior_share (X : ℕ) (large : 2^60 ≤ X) :
    (ForwardSourceShare.priorUpTo X).card ≤
      18822*24*2^65*(ForwardSourceShare.removed326UpTo X).card :=
  ForwardSourceShare.prior_positive_share incidence X large

/-- The forward filter deletes arbitrarily large parents of the first retained support. -/
theorem forward_cofinal (K : ℕ) :
    ∃ B, K < B ∧ SourcePriceReduction.Support B ∧
      sparse Nat.size ForwardSourceCofinal.remaining B = false :=
  ForwardSourceCofinal.cofinal_removed incidence K

#print axioms paper_rows_ok
#print axioms isolated
#print axioms incidence
#print axioms source_price_deleted_share
#print axioms source_price_paid_share
#print axioms forward_removed_share
#print axioms forward_cofinal

end CollatzConjecture.SourcePriceTableDischarge
