import Collatz.Ledger.PowerPairedFiveBuyerJoin

/-!
# Three ordinary paths into the interval of paid 1 mod 3 inputs

The price of this interval is min(6w+1,2m+1). A reverse odd step
in two of the paths gives an endpoint in the correct ternary class.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse)
open PowerPairedHeight (Early Win Derive)
open PowerPairedUnit (edge one_mod)
open PowerAdjacentRules (Slot)
open PowerSixBand (First)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open PowerPairedSlide (half)
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {d b x z m w a h y u v n l r k : ℕ} {t : Slot → ℕ}


theorem unit_three (i : Inv P) (a : y%16=3) :
    P y ↔ P ((3*y-1)/8) := by
  have t:=PowerTriplingBand.step i (x:=y) (by omega)
  unfold PowerTriplingBand.next at t
  exact t.trans ((half i (n:=(9*y+5)/16) (by omega)).trans
    (turn i (by omega) (by omega)).symm)

theorem unit_eleven (i : Inv P) (a : y%32=11) :
    P y ↔ P ((27*y+23)/32) := by
  have t:=PowerTriplingBand.step i (x:=y) (by omega)
  unfold PowerTriplingBand.next at t
  exact t.trans ((turn i (y:=2*((27*y+23)/32)) (by omega) (by omega)).trans
    (halves i _))

theorem unit_twentyThree (i : Inv P) (a : y%32=23) :
    P y ↔ P ((9*y+1)/16) := by
  apply (turn i (y:=(3*y+1)/2) (by omega) (by omega)).trans
  apply (turn i (y:=(9*y+5)/4) (by omega) (by omega)).trans
  apply (turn i (y:=2*(2*((27*y+19)/32))) (by omega) (by omega)).trans
  exact (halves i _).trans ((halves i _).trans (turn i (by omega) (by omega)).symm)

theorem at_three (i : Inv P) (f : First P m) (e : Early P w)
    (p : ¬P y) (a : y%16=3) : 8*edge m w≤3*y-1 := by
  by_contra! l
  exact p ((unit_three i a).mpr (one_mod i f e (by omega) (by omega)))

theorem at_eleven (i : Inv P) (f : First P m) (e : Early P w)
    (p : ¬P y) (a : y%32=11) : 32*edge m w≤27*y+23 := by
  by_contra! l
  exact p ((unit_eleven i a).mpr (one_mod i f e (by omega) (by omega)))

theorem at_twentyThree (i : Inv P) (f : First P m) (e : Early P w)
    (p : ¬P y) (a : y%32=23) : 16*edge m w≤9*y+1 := by
  by_contra! l
  exact p ((unit_twentyThree i a).mpr (one_mod i f e (by omega) (by omega)))

theorem unit_near_shape (i : Inv P) (f : First P m)
    (p : ¬P y) (a : 0<y) (l : 27*y+23 < 32*m) :
    y%32=7 ∨ y%32=15 ∨ y%32=27 ∨ y%32=31 := by
  have e:=(PowerTriplingBand.shape i f ⟨a,l⟩ p).bits
  by_contra g
  exact p ((unit_twentyThree i (by omega)).mpr (f.earlier _ (by omega) (by omega)))

theorem unit_exclude (i : Inv P) (f : First P m) : m%32≠23 := by
  intro a
  exact f.missing ((unit_twentyThree i a).mpr (f.earlier _ (by omega) (by omega)))

theorem unit_prices (i : Inv P) (f : First P m) (e : Early P w)
    (p : ¬P y) (a : y%4=3) (h : 7≤y) (l : y≤edge m w) :
    y%32=7 ∨ y%32=15 ∨ y%32=27 ∨ y%32=31 := by
  have b:=at_three i f e p
  have c:=at_eleven i f e p
  have d:=at_twentyThree i f e p
  by_contra j
  rcases (show y%16=3 ∨ y%32=11 ∨ y%32=23 by omega) with v|v|v
  · have :=b v;omega
  · have :=c v;omega
  have :=d v;omega

#print axioms unit_three
#print axioms unit_eleven
#print axioms unit_twentyThree
#print axioms at_three
#print axioms at_eleven
#print axioms at_twentyThree
#print axioms unit_near_shape
#print axioms unit_exclude
#print axioms unit_prices
end CollatzConjecture.PowerPairedPropagation
