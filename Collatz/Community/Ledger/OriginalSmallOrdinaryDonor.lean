import Collatz.Community.Ledger.OriginalPhysicalComponents
namespace CollatzConjecture.OriginalSmallOrdinaryDonor
open Function
def pin : ℕ := 7306363146034
theorem left : shortcutStep^[127] pin=1 := by decide_cbv
theorem right : shortcutStep^[211] (9*pin-1)=1 := by decide_cbv
theorem price {W : ℕ→ℕ} {h : ℕ} (cheap : W pin < W (82+288*h))
    (a : ReachesOne (82+288*h)) (b : ReachesOne (9*(82+288*h)-1)) :
    ∃ c,0<c ∧ c%9=1 ∧ W c<W (82+288*h) ∧
    OriginalPhysicalComponents.Joined (82+288*h) c ∧ OriginalPhysicalComponents.Joined (9*(82+288*h)-1) (9*c-1) := by
  obtain ⟨i,lo⟩:=(reachesOne_iff_shortcut _).mp a
  obtain ⟨j,hi⟩:=(reachesOne_iff_shortcut _).mp b
  exact ⟨pin,by decide,by decide,cheap,⟨i,127,lo.trans left.symm⟩,⟨j,211,hi.trans right.symm⟩⟩
#print axioms left
#print axioms right
#print axioms price
end CollatzConjecture.OriginalSmallOrdinaryDonor
