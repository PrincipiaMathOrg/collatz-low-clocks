import Collatz.Community.Ledger.Row314NestedPhysicalSupport
import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.Row314BoardB18IssuerKeep

namespace CollatzConjecture.Row314BoardB18MarkedWitness

open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent Guard)
open Row314BoardB16IssuerTest (comp comp_value)
open Row314BoardB18IssuerTest (buyers classify source)
open Row314NestedSiblingRule (Mark Base)
open Row314BoardB18IssuerKeep (Hull)

abbrev buyer (j : ℕ) := 129265426+150994944*j

/-- The stated owner of any original terminal on the B18 row has the physical
chart determined by the original selector and Keep licence. -/
theorem at_issuer (graph : Row314BoardB18IssuerTest.Good 0 4865) {j h : ℕ} (phase : h%8=7)
    (keep : Row314TwoFamilyIndependentPointed.Keep (parent h))
    (term : Row314CostedPointed.terminal h (buyer j)) :
    Hull (parent h) (buyer j) := by
  obtain ⟨z,picked,used,_⟩ := term
  obtain ⟨p,mp,index,outgate,w,param⟩ := classify graph used
    (f:=⟨129265426,150994944⟩) (j:=j) (by decide +kernel) rfl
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
  have hh := Row314BoardB18IssuerKeep.output mp w keep
  rw [param] at outgate
  rw [address, outgate]
  exact hh

/-- Retains the actual residual and its actual terminal for the mixed first-failure argument. -/
theorem required (graph : Row314BoardB18IssuerTest.Good 0 4865) (j : ℕ) (extra : ℕ → Prop) (mark : Mark extra (buyer j)) :
    ∃ h, Guard h ∧ Base extra h ∧ h%8=7 ∧ Row314CostedPointed.terminal h (buyer j) ∧
         Hull (parent h) (buyer j) := by
  rcases mark with ⟨_,h,gd,res,phase,term,_⟩
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,active⟩
    · omega
    · exact active
  exact ⟨h,gd,res,phase,term,at_issuer graph phase keep term⟩

#print axioms at_issuer
#print axioms required
end CollatzConjecture.Row314BoardB18MarkedWitness
