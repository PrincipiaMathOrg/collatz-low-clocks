import Collatz.Community.Ledger.Row314BoardT12IssuerClosed
import Collatz.Community.Ledger.Row314BoardT12IssuerKeep
import Collatz.Community.Ledger.Row314BoardT12Shield
import Collatz.Community.Ledger.Row314BoardTernaryIssuerFamilies
import Collatz.Community.Ledger.Row314CompFiveLocate

namespace CollatzConjecture.Row314BoardT12Family
open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent)
open Row314BoardOriginalRemaining (Family Required)
open Row314BoardT12IssuerTest (buyers classify comp comp_value source)
open Row314NestedSiblingRule (Mark)

/-- A mark would require Keep at the very same issuer and parameter chosen for this terminal. -/
theorem unmarked {f : Form} (mf : f∈buyers) (j : ℕ) (extra : ℕ → Prop) :
    ¬Mark extra (value f j) := by
  rintro ⟨_,h,_,res,clock,⟨z,picked,used,_⟩,_⟩
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,active⟩
    · omega
    · exact active
  obtain ⟨p,mp,index,w,param⟩ := classify Row314BoardT12IssuerClosed.complete used mf rfl
  obtain ⟨other,chosen,lookup,physical,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  have same : other=z := Option.some.inj (chosen.symm.trans picked)
  subst other
  rw [index] at lookup
  have form := source mp lookup
  have address : parent h = value (comp p.source p.phase) w := by
    calc
      parent h = 2098+2304*(h/8) := by change 82+288*h=_; omega
      _ = value z.claim.form z.parameter := physical.symm
      _ = _ := by rw [comp_value,form,param]
  rw [address] at keep
  exact Row314BoardT12IssuerKeep.no_keep mp w keep


/-- The authentic even-height callback has neither a Shield nor a Mark on T1.2. -/
theorem t12 (P : ℕ → Prop) : Family P 25 := by
  intro j
  let u := 40725667 + 50331648*j
  change Required P u
  intro _ cb _ _ _
  have addr : parent (2*u) = value Row314BoardT12Shield.buyer j := by
    change 82+288*(2*(40725667+50331648*j)) = 23457984274+28991029248*j
    omega
  rcases cb with ⟨res,_⟩ | mark
  · rcases res.1 with ⟨_,shield⟩ | ⟨odd,_⟩
    · change Row314TwoFamilyIndependentFootprints.Shield (Row314CommonRank.parent (2*u)) at shield
      rw [addr] at shield
      exact (Row314BoardT12Shield.outside j shield).elim
    · omega
  · rw [addr] at mark
    exact (unmarked (f:=Row314BoardT12Shield.buyer) (by decide +kernel) j _ mark).elim

/-- The original 24 binary families and the single ternary family T3.1. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ i : Fin 34, i.val < 24 ∨ i.val = 28 → Family P i := by
  rw [Row314BoardTernaryIssuerFamilies.remaining_iff inv]
  constructor
  · intro all i allowed
    have miss (t : Fin 34) (ht : 24 ≤ t.val ∧ t.val ≠ 28) : i ≠ t := by
      rintro rfl
      omega
    exact all i (miss 24 (by decide)) (miss 26 (by decide)) (miss 27 (by decide))
      (miss 29 (by decide)) (miss 30 (by decide)) (miss 31 (by decide))
      (miss 32 (by decide)) (miss 33 (by decide))
  · intro all i h24 h26 h27 h29 h30 h31 h32 h33
    by_cases h25 : i = 25
    · exact h25 ▸ t12 P
    apply all
    have allowed : ∀ v : Fin 34, v ≠ 24 → v ≠ 25 → v ≠ 26 → v ≠ 27 →
        v ≠ 29 → v ≠ 30 → v ≠ 31 → v ≠ 32 → v ≠ 33 → v.val < 24 ∨ v.val = 28 :=
      by decide +kernel
    exact allowed i h24 h25 h26 h27 h29 h30 h31 h32 h33

theorem remaining_count :
    (Finset.univ.filter (fun i : Fin 34 => i.val < 24 ∨ i.val = 28)).card = 25 :=
  by decide +kernel

#print axioms unmarked
#print axioms t12
#print axioms remaining_iff
#print axioms remaining_count
end CollatzConjecture.Row314BoardT12Family
