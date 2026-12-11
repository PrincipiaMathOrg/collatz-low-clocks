import Collatz.Community.Ledger.TriplingForwardBandResidual

/-! Compare two literal original-wallet receipts with the historical `Residual4`
    classifier and the quadratic forward band. The first parent comes from paper
    row zero and the second from row 1866. The comparison itself uses only the
    physical parent, so it is independent of the two source certificates. -/
namespace CollatzConjecture.OriginalWalletOverlap

open Function TriplingShortAncestorResidual TriplingFullHorizonResidual TriplingForwardBandResidual

abbrev first : ℕ := 159832313212120392674224810
abbrev second : ℕ := 5363557847567627456219914

private theorem residual_of_upper {B : ℕ} (phase : 10+144*(B/144)=B)
    (clock : TriplingSymmetricResidual.clock B=B.log2+1)
    (fwd : ResistantTwoBlockNative.forwardCheck B (9*B-1)=false)
    (bank : TriplingExactWordDecision.bank B (6*B-1)=false)
    (miss : search B (B.log2+1) (9*B-1)=false) : Residual4 B := by
  have short : shortAncestor B (9*B-1)=false := (reverse_search_eq B _).symm.trans miss
  change test4 (B/144)=false
  unfold test4 TriplingSymmetricResidual.test TriplingSymmetricResidual.pairSearch fullPair extended TriplingExactWordDecision.improved
  simp only [phase,clock,fwd,bank,short,miss,
    Bool.or_false,Bool.and_false]

private theorem band_of_hits {B i k : ℕ}
    (lo : bandSearch B (B^2) shortcutStep i B=true)
    (hi : bandSearch B (B^2) shortcutStep k (9*B-1)=true) : bandPair B=true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · obtain ⟨j,_,visit⟩ := (bandSearch_iff ..).mp lo
    exact (forwardBand_iff ..).mpr ⟨j,visit⟩
  · obtain ⟨j,_,visit⟩ := (bandSearch_iff ..).mp hi
    exact (forwardBand_iff ..).mpr ⟨j,visit⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem first_search : search first (first.log2+1) (9*first-1)=false := by
  rw [← TriplingResidual4Witness.prunedSearch_eq]
  decide +kernel

private theorem second_search : search second (second.log2+1) (9*second-1)=false := by
  rw [← TriplingResidual4Witness.prunedSearch_eq]
  decide +kernel

theorem first_residual4 : Residual4 first :=
  residual_of_upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) first_search

theorem second_residual4 : Residual4 second :=
  residual_of_upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) second_search

/-- The first original-wallet entries occur at clocks 20 and 200, respectively. -/
theorem first_clocks :
    bandSearch first (first^2) shortcutStep 19 first=false ∧
    bandSearch first (first^2) shortcutStep 20 first=true ∧
    bandSearch first (first^2) shortcutStep 199 (9*first-1)=false ∧
    bandSearch first (first^2) shortcutStep 200 (9*first-1)=true ∧
    shortcutStep^[20] first=457283916126595666907 ∧
    shortcutStep^[200] (9*first-1)=735545842198204039714 := by decide +kernel

/-- The first original-wallet entries occur at clocks 97 and 151, respectively. -/
theorem second_clocks :
    bandSearch second (second^2) shortcutStep 96 second=false ∧
    bandSearch second (second^2) shortcutStep 97 second=true ∧
    bandSearch second (second^2) shortcutStep 150 (9*second-1)=false ∧
    bandSearch second (second^2) shortcutStep 151 (9*second-1)=true ∧
    shortcutStep^[97] second=24299991716609592002 ∧
    shortcutStep^[151] (9*second-1)=22496192528714304040 := by decide +kernel

theorem first_band : bandPair first=true := band_of_hits first_clocks.2.1 first_clocks.2.2.2.1

theorem second_band : bandPair second=true := band_of_hits second_clocks.2.1 second_clocks.2.2.2.1

theorem first_comparison : Residual4 first ∧ ¬ResidualBand first :=
  ⟨first_residual4,fun h => Bool.noConfusion (first_band.symm.trans h.2)⟩

theorem second_comparison : Residual4 second ∧ ¬ResidualBand second :=
  ⟨second_residual4,fun h => Bool.noConfusion (second_band.symm.trans h.2)⟩

#print axioms first_clocks
#print axioms second_clocks
#print axioms first_comparison
#print axioms second_comparison
end CollatzConjecture.OriginalWalletOverlap
