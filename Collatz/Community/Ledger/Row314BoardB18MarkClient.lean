import Collatz.Community.Ledger.Row314BoardB18Mark

namespace CollatzConjecture.Row314BoardB18MarkClient
open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Mark Base)
open Row314BoardB18Mark (buyer)

/-- Every actual mark supplies the same guarded height and terminal, a single
natural cofactor, and all three original coordinates on one of the two hulls. -/
theorem coordinates {j : ℕ} {extra : ℕ → Prop} (mark : Mark extra (buyer j)) :
    ∃ h t, Guard h ∧ Base extra h ∧ h%8=7 ∧ Row314CostedPointed.terminal h (buyer j) ∧
      ((parent h=541234+1119744*t ∧ buyer j=189174935314+391378894848*t ∧ j=1252+2592*t) ∨
       (parent h=21597490+35831808*t ∧ buyer j=1791382286098+2972033482752*t ∧ j=11863+19683*t)) := by
  obtain ⟨h,g,r,p,u,t,hull⟩ := Row314BoardB18Mark.required j extra mark
  refine ⟨h,t,g,r,p,u,?_⟩
  rcases hull with ⟨hs,hb⟩ | ⟨hs,hb⟩
  · exact Or.inl ⟨hs,hb,by unfold buyer at hb; omega⟩
  · exact Or.inr ⟨hs,hb,by unfold buyer at hb; omega⟩

#print axioms coordinates
end CollatzConjecture.Row314BoardB18MarkClient
