import Collatz.Community.Ledger.Row314BoardOriginalRemaining
import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.Row314BoardAxisIssuerKeep
import Collatz.Community.Ledger.Row314BoardAxisIssuerClosed

namespace CollatzConjecture.Row314BoardAxisMark
open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent)
open Row314BoardB16IssuerTest (comp comp_value)
open Row314BoardAxisIssuerTest (buyers classify source)
open Row314NestedSiblingRule (Mark)

/-- Every marked buyer on the 19-bit axis belongs to one physical progression. -/
theorem required (j : ℕ) (extra : ℕ → Prop) (mark : Mark extra (204762898+301989888*j)) :
    ∃ t, 204762898+301989888*j=1923211028885266+3043362286338048*t := by
  rcases mark with ⟨_,h,_,res,clock,⟨z,picked,used,_⟩,_⟩
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,active⟩
    · omega
    · exact active
  obtain ⟨p,mp,index,outgate,w,param⟩ := classify Row314BoardAxisIssuerClosed.complete used (f:=⟨204762898,301989888⟩) (j:=j) (by decide +kernel) rfl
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
  obtain ⟨t,hit⟩ := Row314BoardAxisIssuerKeep.output mp w keep
  rw [param] at outgate
  exact ⟨t,outgate.trans hit⟩

/-- In the cofactor of the original 19-bit progression, a Mark can occur in just one
of 10,077,696 residue classes. The converse is not assumed. -/
theorem required_parameter (j : ℕ) (extra : ℕ → Prop)
    (h : Mark extra (204762898+301989888*j)) : ∃ t, j=6368461+10077696*t := by
  obtain ⟨t,hb⟩ := required j extra h
  exact ⟨t,by omega⟩

theorem unmarked20 (j : ℕ) (extra : ℕ → Prop) : ¬Mark extra (82+576*(355491+1048576*j)) := by
  intro h
  have e : 82+576*(355491+1048576*j)=204762898+301989888*(0+2*j) := by ring
  rw [e] at h
  obtain ⟨t,bad⟩ := required _ extra h
  omega

theorem unmarked21 (j : ℕ) (extra : ℕ → Prop) : ¬Mark extra (82+576*(1928355+2097152*j)) := by
  intro h
  have e : 82+576*(1928355+2097152*j)=204762898+301989888*(3+4*j) := by ring
  rw [e] at h
  obtain ⟨t,bad⟩ := required _ extra h
  omega

theorem unmarked22 (j : ℕ) (extra : ℕ → Prop) : ¬Mark extra (82+576*(879779+4194304*j)) := by
  intro h
  have e : 82+576*(879779+4194304*j)=204762898+301989888*(1+8*j) := by ring
  rw [e] at h
  obtain ⟨t,bad⟩ := required _ extra h
  omega

theorem unmarked23 (j : ℕ) (extra : ℕ → Prop) : ¬Mark extra (82+576*(2976931+8388608*j)) := by
  intro h
  have e : 82+576*(2976931+8388608*j)=204762898+301989888*(5+16*j) := by ring
  rw [e] at h
  obtain ⟨t,bad⟩ := required _ extra h
  omega

theorem unmarked24 (j : ℕ) (extra : ℕ → Prop) : ¬Mark extra (82+576*(15559843+16777216*j)) := by
  intro h
  have e : 82+576*(15559843+16777216*j)=204762898+301989888*(29+32*j) := by ring
  rw [e] at h
  obtain ⟨t,bad⟩ := required _ extra h
  omega

#print axioms required
end CollatzConjecture.Row314BoardAxisMark
