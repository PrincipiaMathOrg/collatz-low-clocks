import Collatz.Community.Ledger.Row314OriginalPriceWindow

namespace CollatzConjecture.Row314PairedOppositeWindows

open Row314CriticalOriginal (old)
open OneFamilyChainEndToEnd (V)
open Row314OriginalPriceWindow (FirstOpposite scale)

/-- Two least positive inputs opposite to the same label at one must be equal. -/
theorem first_unique {P : ℕ → Prop} {m n : ℕ}
    (hm : FirstOpposite P m) (hn : FirstOpposite P n) : m = n := by
  obtain lt | eq | gt := lt_trichotomy m n
  · exact False.elim (hm.2.1 (hn.2.2 m hm.1 lt))
  · exact eq
  · exact False.elim (hn.2.1 (hm.2.2 n hn.1 gt))

/-- The two physical price bounds and the common octave at the same least opposite. -/
structure CommonWindow (P : ℕ → Prop) (b c m : ℕ) : Prop where
  first : FirstOpposite P m
  odd : m % 2 = 1
  three_price : old b < 2^1029*m
  three_upper : m ≤ 4*b-1
  sparse_price : V c < 196609*m
  sparse_upper : m ≤ 4*c-1
  sparse_residue : c % 144 = 10
  sparse_rank : V c = c
  scales : ∃ i : Fin 1032, ∃ j : Fin 21,
    2^Nat.log2 m = scale b i ∧ 2^Nat.log2 m = scale c j

/-- Two original-Below disagreements for the same invariant force a common dyadic scale. -/
theorem common_window {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {b c : ℕ}
    (pb : 0 < b) (floorB : b ≤ old b) (belowB : Row314CommonRank.Below old P b)
    (badB : ¬ThreeLowPairRank.Q P b) (pc : 0 < c) (keep : TriplingMersenneSupport.S c)
    (belowC : TriplingAgreementBelowWith V P c) (badC : ¬TriplingOneFamilySparseRequests.Q P c) :
    ∃ m, CommonWindow P b c m := by
  obtain ⟨m,first,odd,threePrice,threeUpper,i,ei⟩ :=
    Row314OriginalPriceWindow.three_at inv pb floorB belowB badB
  obtain ⟨residue,rank,n,other,_,sparsePrice,sparseUpper,j,ej⟩ :=
    Row314OriginalPriceWindow.sparse inv pc keep belowC badC
  have eq : n = m := first_unique other first
  subst n
  exact ⟨m,first,odd,threePrice,threeUpper,sparsePrice,sparseUpper,residue,rank,i,j,ei,ej⟩

end CollatzConjecture.Row314PairedOppositeWindows
