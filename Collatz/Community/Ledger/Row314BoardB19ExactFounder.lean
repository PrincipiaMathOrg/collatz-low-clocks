import Collatz.Community.Ledger.Row314BoardB19Mark

namespace CollatzConjecture.Row314BoardB19ExactFounder

open ThreeHeightSixGateCertificates (value)
open Row314BoardB16IssuerTest (comp comp_value)
open Row314BoardB19IssuerTest (ports source)
open Row314BoardB19Mark (buyer)
open Row314CommonRank (parent Guard)
open Row314NestedSiblingRule (Mark Base)

/-- Keep identifies the single physical catalogue port with its original parameter. -/
theorem at_issuer {j h : ℕ} (phase : h % 8 = 7)
    (keep : Row314TwoFamilyIndependentPointed.Keep (parent h))
    (term : Row314CostedPointed.terminal h (buyer j)) :
    ∃ u, j = 1011 + 19683*u ∧ parent h = 3681586 + 71663616*u := by
  obtain ⟨z,picked,used,_⟩ := term
  obtain ⟨p,mp,index,outgate,w,param⟩ := Row314BoardB19IssuerClosed.classify (j := j) used rfl
  obtain ⟨other,chosen,lookup,physical,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  have same : other = z := Option.some.inj (chosen.symm.trans picked)
  subst other
  rw [index] at lookup
  have form := source mp lookup
  have address : parent h = value (comp p.source p.phase) w := by
    calc
      parent h = 2098+2304*(h/8) := by change 82+288*h=_; omega
      _ = value z.claim.form z.parameter := physical.symm
      _ = _ := by rw [comp_value,form,param]
  rw [address] at keep
  have idx := Row314BoardB19IssuerKeep.index mp w keep
  have entries : ports.all (fun q => decide (q.index ≠ 2526 ∨
      (q.source=⟨3681586,8957952⟩ ∧ q.phase=⟨0,8⟩ ∧ q.gate=⟨305365544722,743008370688⟩))) = true := by
    decide +kernel
  obtain ne | ⟨hs,hp,hg⟩ := of_decide_eq_true (List.all_eq_true.mp entries p mp)
  · exact (ne idx).elim
  · rw [param,hp,hg] at outgate
    change 53767954+301989888*j = 305365544722+743008370688*(0+8*w) at outgate
    rw [hs,hp] at address
    change parent h = 3681586+71663616*w at address
    exact ⟨w,by omega,address⟩

/-- An arbitrary original mark retains the exact buyer and issuer on the same natural lift. -/
theorem original (j : ℕ) (extra : ℕ → Prop) (mark : Mark extra (buyer j)) :
    ∃ u h, j = 1011 + 19683*u ∧ parent h = 3681586 + 71663616*u ∧
      Guard h ∧ Base extra h ∧ h % 8 = 7 := by
  rcases mark with ⟨_,h,gd,res,phase,term,_⟩
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,active⟩
    · omega
    · exact active
  obtain ⟨u,hj,hs⟩ := at_issuer phase keep term
  exact ⟨u,h,hj,hs,gd,res,phase⟩

#print axioms at_issuer
#print axioms original

end CollatzConjecture.Row314BoardB19ExactFounder
