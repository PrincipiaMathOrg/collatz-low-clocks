import Collatz.Community.Ledger.Row314BoardPrefixRepresentatives

namespace CollatzConjecture.Row314BoardMarkedOrigin

open Row314BoardPrefixRepresentatives (buyer input markedIndex marked_off_shield)
open Row314NestedSiblingRule (Base Mark)
open Row314CommonRank (Guard parent Paid)
open Row314BoardOriginalRemaining (Required)
open Row314BoardB16IssuerTest (comp comp_value)
open Row314BoardAxisIssuerTest (classify source ports)
open ThreeHeightSixGateCertificates (value)
open private classifyKeep from Collatz.Community.Ledger.Row314BoardAxisIssuerKeep

abbrev issuer (s : ℕ) := 80509935 + 127401984*s
noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high Row314TwoFamilyIndependentPointed.fee

/-- A mark at this cofactor forces the residual at the same cofactor of the
unique physical issuer. No nonconstructive choice of a different issuer is needed. -/
theorem origin (s : ℕ) (extra : ℕ → Prop) (hm : Mark extra (buyer (markedIndex s))) :
    Guard (issuer s) ∧ Base extra (issuer s) := by
  rcases hm with ⟨_,h,gd,res,clock,⟨z,chosen,used,_⟩,_⟩
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,active⟩
    · omega
    · exact active
  obtain ⟨p,mp,index,outgate,w,param⟩ := classify Row314BoardAxisIssuerClosed.complete used
    (f:=⟨204762898,301989888⟩) (j:=markedIndex s) (by decide +kernel) rfl
  obtain ⟨other,picked,lookup,physical,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  cases Option.some.inj (picked.symm.trans chosen)
  rw [index] at lookup
  have form := source mp lookup
  have address : parent h = value (comp p.source p.phase) w := by
    calc
      parent h = 2098+2304*(h/8) := by change 82+288*h=_; omega
      _ = _ := physical.symm
      _ = _ := by rw [comp_value,form,param]
  rw [address] at keep
  have which := (classifyKeep mp w keep).1
  have pins : ports.all (fun q => decide (q.index ≠ 2526 ∨
      (q.source=⟨3681586,8957952⟩ ∧ q.phase=⟨4,8⟩ ∧ q.gate=⟨305365544722,743008370688⟩))) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp pins p mp) with excluded | ⟨src,ph,gate⟩
  · contradiction
  rw [src,ph] at address
  rw [param,ph,gate] at outgate
  change 82+288*h = 39513394+71663616*w at address
  change 204762898+301989888*(6368461+10077696*s) =
    305365544722+743008370688*(4+8*w) at outgate
  have eqn : h = issuer s := by unfold issuer; omega
  exact eqn ▸ And.intro gd res

/-- Any genuine stock purchase at the unique issuer removes the whole original
callback at the output for every predicate. -/
theorem from_paid (P : ℕ → Prop) (s : ℕ) (paid : Paid stock (issuer s)) :
    Required P (input (markedIndex s)) := by
  intro _ cb _ _ _
  have address : parent (2*input (markedIndex s)) = buyer (markedIndex s) := by
    unfold parent input buyer; omega
  rcases cb with ⟨res,_⟩ | hm
  · rcases res.1 with ⟨_,sh⟩ | ⟨odd,_⟩
    · change Row314TwoFamilyIndependentFootprints.Shield (parent (2*input (markedIndex s))) at sh
      exact (marked_off_shield s (address ▸ sh)).elim
    · omega
  · rw [address] at hm
    exact ((origin s _ hm).2.2.2.2.1 paid).elim

#print axioms origin
#print axioms from_paid
end CollatzConjecture.Row314BoardMarkedOrigin
