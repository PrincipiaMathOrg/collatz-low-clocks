import Collatz.Community.Ledger.Row314BoardB16IssuerClosed
import Collatz.Community.Ledger.Row314BoardB16IssuerKeep
import Collatz.Community.Ledger.Row314BoardB16Shield
import Collatz.Community.Ledger.Row314BoardT12Family
import Collatz.Community.Ledger.Row314BoardIssuerVisibility
import Collatz.Community.Ledger.Row314CompFiveLocate

namespace CollatzConjecture.Row314BoardB16Family
open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent)
open Row314BoardOriginalRemaining (Family Required)
open Row314BoardB16IssuerTest (buyers ports classify comp comp_value source)
open Row314NestedSiblingRule (Mark)

/-- A mark would require Keep at the very same issuer and parameter chosen for this terminal. -/
theorem unmarked {f : Form} (mf : f∈buyers) (j : ℕ) (extra : ℕ → Prop) :
    ¬Mark extra (value f j) := by
  rintro ⟨_,h,_,res,clock,⟨z,picked,used,_⟩,_⟩
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,active⟩
    · omega
    · exact active
  obtain ⟨p,mp,index,w,param⟩ := classify Row314BoardB16IssuerClosed.complete used mf rfl
  obtain ⟨other,chosen,lookup,physical,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  have same : other=z := Option.some.inj (chosen.symm.trans picked)
  subst other
  have selected := Row314BoardIssuerVisibility.picked picked
  rw [index] at selected
  have active : Row314BoardB16IssuerKeep.live p = true := by
    have all : ports.all (fun q => !Row314BoardIssuerVisibility.visible q.index || Row314BoardB16IssuerKeep.live q)=true := by decide +kernel
    simpa only [selected,Bool.not_true,Bool.false_or] using List.all_eq_true.mp all p mp
  rw [index] at lookup
  have form := source mp lookup
  have address : parent h = value (comp p.source p.phase) w := by
    calc
      parent h = 2098+2304*(h/8) := by change 82+288*h=_; omega
      _ = value z.claim.form z.parameter := physical.symm
      _ = _ := by rw [comp_value,form,param]
  rw [address] at keep
  exact Row314BoardB16IssuerKeep.no_keep mp active w keep


/-- The authentic even-height callback has neither a Shield nor a Mark on binary row 16. -/
theorem b16 (P : ℕ → Prop) : Family P 15 := by
  intro j
  let u := 60579 + 65536*j
  change Required P u
  intro _ cb _ _ _
  have addr : parent (2*u) = value Row314BoardB16Shield.buyer j := by
    change 82+288*(2*(60579+65536*j)) = 34893586+37748736*j
    omega
  rcases cb with ⟨res,_⟩ | mark
  · rcases res.1 with ⟨_,shield⟩ | ⟨odd,_⟩
    · change Row314TwoFamilyIndependentFootprints.Shield (parent (2*u)) at shield
      rw [addr] at shield
      exact (Row314BoardB16Shield.outside j shield).elim
    · omega
  · rw [addr] at mark
    exact (unmarked (f:=Row314BoardB16Shield.buyer) (by decide +kernel) j _ mark).elim

/-- Original callbacks on the other 23 binary board rows and T3.1 suffice. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ i : Fin 34, (i.val < 24 ∧ i.val ≠ 15) ∨ i.val = 28 → Family P i := by
  rw [Row314BoardT12Family.remaining_iff inv]
  constructor
  · intro all i hi
    exact all i (hi.imp And.left id)
  · intro all i hi
    by_cases b : i = 15
    · subst i
      exact b16 P
    · have hn : i.val ≠ 15 := by
        intro h
        exact b (Fin.ext h)
      exact all i (hi.imp (fun h => ⟨h,hn⟩) id)

theorem remaining_count :
    (Finset.univ.filter (fun i : Fin 34 => (i.val < 24 ∧ i.val ≠ 15) ∨ i.val = 28)).card = 24 :=
  by decide +kernel

#print axioms unmarked
#print axioms b16
#print axioms remaining_iff
end CollatzConjecture.Row314BoardB16Family
