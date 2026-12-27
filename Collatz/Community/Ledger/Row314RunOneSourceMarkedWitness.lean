import Collatz.Community.Ledger.Row314NestedPhysicalSupport
import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.Row314RunOneSourceIssuerKeep

namespace CollatzConjecture.Row314RunOneSourceMarkedWitness

open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent Guard)
open Row314BoardB16IssuerTest (comp comp_value)
open Row314RunOneSourceIssuerTest (buyers classify source)
open Row314NestedSiblingRule (Mark Base)
open Row314RunOneSourceIssuerKeep (src)

abbrev buyer (j : ℕ) := 8595730+9437184*j

/-- The stated owner of any original terminal on the exact full signed tube row has the original 4575 source progression determined by the original selector and Keep licence. -/
theorem at_issuer (graph : Row314RunOneSourceIssuerTest.Good 0 4865) {j h : ℕ} (phase : h%8=7)
    (keep : Row314TwoFamilyIndependentPointed.Keep (parent h))
    (term : Row314CostedPointed.terminal h (buyer j)) :
    (∃ t, parent h=src t ∧ j=321148848+1162261467*t) := by
  obtain ⟨z,picked,used,_⟩ := term
  obtain ⟨p,mp,index,outgate,w,param⟩ := classify graph used
    (f:=⟨8595730,9437184⟩) (j:=j) (by decide +kernel) rfl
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
  obtain ⟨t,st⟩ := Row314RunOneSourceIssuerKeep.index mp w keep
  refine ⟨t,address.trans st,?_⟩
  rw [param] at outgate
  simp only [Row314RunOneSourceIssuerTest.ports,List.mem_cons,List.not_mem_nil,or_false] at mp
  rcases mp with rfl | rfl | rfl | rfl <;>
    dsimp [buyer,src,comp,value] at st outgate <;> omega

/-- Retains the actual residual and its terminal at the same physical buyer. -/
theorem required (graph : Row314RunOneSourceIssuerTest.Good 0 4865) (j : ℕ) (extra : ℕ → Prop) (mark : Mark extra (buyer j)) :
    ∃ h, Guard h ∧ Base extra h ∧ h%8=7 ∧ Row314CostedPointed.terminal h (buyer j) ∧
         (∃ t, parent h=src t ∧ j=321148848+1162261467*t) := by
  rcases mark with ⟨_,h,gd,res,phase,term,_⟩
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,active⟩
    · omega
    · exact active
  exact ⟨h,gd,res,phase,term,at_issuer graph phase keep term⟩

#print axioms at_issuer
#print axioms required
end CollatzConjecture.Row314RunOneSourceMarkedWitness
