import Collatz.Ledger.TriplingLowSecondaryShortClosure
import Collatz.Community.Ledger.TriplingInitialInterval38

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace CollatzConjecture.TriplingWidthOneSecondaryEight

/-- The width-one replay at depth two, phase zero and upper clock three
is completely funded at secondary width eight. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v w : ℕ}
    (hv : Odd v) (shape : 81*u=1+8*v) (width : 3*v+1=512*w)
    (below : TriplingAgreementBelowWith W P (4*u)) : P (4*u) ↔ P (9*(4*u)-1) := by
  have mass : 243*u+5=4096*w := by omega
  let k := w/27
  have rem : w=23+27*k := by dsimp [k]; omega
  have oddstep (a b : ℕ) (key : a%2=1) (dest : 3*a+1=2*b) : P a ↔ P b := by
    have ht : shortcutStep a=b := by simp only [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr key))]; omega
    exact ht ▸ hp a
  have evenstep (b : ℕ) : P (2*b) ↔ P b := by simpa [shortcutStep] using hp (2*b)
  have c1 := oddstep (27+32*k) (41+48*k) (by omega) (by omega)
  have c2 := oddstep (41+48*k) (62+72*k) (by omega) (by omega)
  have c3 : P (62+72*k) ↔ P (31+36*k) := by rw [show 62+72*k=2*(31+36*k) by ring]; exact evenstep _
  have c4 := oddstep (31+36*k) (1+2*w) (by omega) (by omega)
  have rank := (extendedTriplingWeight_ge (4*u)).trans (hw.1 _)
  have smallW := TriplingInitialInterval38.initial_interval hp hw below (n:=w) (by omega)
    (lt_of_lt_of_le (by omega : 38*w<4*u) rank)
  have smallZ := TriplingInitialInterval38.initial_interval hp hw below (n:=27+32*k) (by omega)
    (lt_of_lt_of_le (by omega : 38*(27+32*k)<4*u) rank)
  have labels : P (1+2*w) ↔ P w := (c1.trans (c2.trans (c3.trans c4))).symm.trans
    (smallZ.trans smallW.symm)
  exact (triplingAgreement_iff_lowClockSecondaryWidthOne hp (d:=2) (δ:=0) (g:=3) (s:=8)
    (by decide) (by decide) (by decide) (by decide) hv shape width (by decide) (by decide)).mpr labels

#print axioms agreement
end CollatzConjecture.TriplingWidthOneSecondaryEight
