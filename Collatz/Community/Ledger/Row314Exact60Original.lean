import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314Exact60Original
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314CommonRank (Below parent Paid)
open Row314NestedSiblingRule (Mark)
open ThreeLowPairRank (Q)

abbrev buyer (n : ℕ) := 82+576*(1609978177900919371+4611686018427387904*n)
abbrev source (t : ℕ) := 257669665281531353125177138+278851018446969680223535104*t
noncomputable abbrev stock := Row314RunOneSourceOriginal.stock
abbrev Funded := ∀ {h t : ℕ}, parent h=source t → Paid stock h ∨ Row314PaidCrossed.Crossed stock h

private theorem buyer_index (n : ℕ) : buyer n=Row314RunOneSourceOriginal.buyer (98265269647272+281474976710656*n) := by
  unfold buyer Row314RunOneSourceOriginal.buyer
  omega

private theorem at_index (pay : Funded) (n : ℕ) : Row314RunOneSourceOriginal.FundedAt (98265269647272+281474976710656*n) := by
  intro h t atS hj
  obtain ⟨k,hh⟩ := Row314RunOneSourceIndex.source_parameter (a:=98265269647272) (m:=281474976710656) (r:=260094309277032)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hj
  apply pay (t:=k)
  rw [hh] at atS
  unfold Row314RunOneSourceOriginal.source Row314RunOneSourceIssuerKeep.src at atS
  unfold source
  omega

theorem source_stock (t : ℕ) : stock (source t)=2^65*source t := by
  have eq : source t = 273737926450+990677827584*(260094309277032+281474976710656*t) := by unfold source; omega
  rw [eq]
  exact Row314RunOneSourceOriginalClient.selected_stock _

theorem outside (n : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (buyer n) := by
  rw [buyer_index]
  exact Row314RunOneSourceOriginal.outside _

theorem not_marked (pay : Funded) (n : ℕ) : ¬Mark Extra (buyer n) := by
  rw [buyer_index]
  exact Row314RunOneSourceOriginal.not_marked _ (at_index pay n)

theorem original (pay : Funded) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below Row314CriticalOriginal.old P (buyer n)) :
    Q P (buyer n) := by
  rw [buyer_index] at below ⊢
  exact Row314RunOneSourceOriginal.original _ (at_index pay n) inv below

#print axioms outside
#print axioms source_stock
#print axioms original
end CollatzConjecture.Row314Exact60Original
