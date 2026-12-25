import Collatz.Ledger.PowerSixAddress

/-!
# Exit from the common price class

The three-step exit has residue 1 mod 3 and lies below the sixfold
target. No first ordinary failure is 13 mod 32. If a price failure
occurs on that class, its exit must be 7 mod 12, at an earlier index
whose true price has increased. This forces a strict switch of order.
-/
namespace CollatzConjecture.PowerSixExit
open PowerPairTransfer (Inv)
open PowerSixOrbit (middle head early earlier right)
open PowerSixShort (turn)
open PowerSixOrder (Below)
open PowerSixTariff (price label positive unit)
open PowerSixFunds (ones quarter)
open PowerSixAddress (low_mode)
open PowerBoundaryQuartet (halves)
open Row314UnitCore (First)
open PowerSixPair (Pair)
set_option maxRecDepth 66000
set_option maxHeartbeats 94000000

variable {P : ℕ → Prop} {x y u v b k : ℕ} {H : ℕ → ℕ}

def out (x : ℕ) := (27*x+1)/32

theorem orient (r : x%16=13) (h : head (middle x)%4=1) : x%32=13 := by
  rw [head,dite_eq_left (by unfold middle;omega),
    head,dite_eq_left (by unfold middle;omega),
    head,dite_eq_right (by unfold middle;omega)] at h
  unfold middle at h
  omega

theorem steps (inv : Inv P) (r : x%32=13) :
    P (early x) ↔ P (6*out x+1) := by
  let a:=(27*x+5)/4
  have g:=turn inv (x:=early x) (y:=a) (by unfold early;omega)
    (by unfold early a;omega)
  have w:=turn inv (x:=a) (y:=2*(6*out x+1)) (by unfold a;omega)
    (by unfold a out;omega)
  exact g.trans (w.trans (halves inv _))

theorem cross (inv : Inv P) (r : x%32=13) :
    P (6*x+1) ↔ P (6*out x+1) :=
  (right inv (by omega) (PowerSixQuote.four (by unfold middle;omega))).symm.trans
    ((earlier inv (by omega)).trans (steps inv r))

theorem paid (inv : Inv P) (one : P 1) (l : Below P x) (r : x%32=13) :
    P (6*x+1) :=
  (cross inv r).mpr (ones inv one l (by omega) (by unfold out;omega))

theorem low_head (inv : Inv P) (o : y%2=1) (g : 9*y+1 < 2*b)
    (f : First P b) (l : P b ↔ P (6*y+1)) : head (middle y)%4=3 := by
  by_contra! z
  have a:=PowerSixOrbit.odd (a:=middle y) (by unfold middle;omega)
  have w:=(right inv o (by omega)).symm.trans (earlier inv o)
  exact f.differs (l.trans (w.trans (f.prior _ (by unfold early;omega)
    (by unfold early;omega) (by unfold early;omega))))

theorem last (inv : Inv P) (r : x%32=13) (f : First P (early x)) : x%64=13 := by
  by_contra! z
  have d:=(steps inv r).trans (quarter inv (by unfold out;omega))
  apply f.differs
  exact d.trans (f.prior _ (by unfold out;omega) (by unfold out;omega)
    (by unfold out early;omega))

def Tight (x : ℕ) :=
  x%64=13 ∧ out x%2=1 ∧ out x < x ∧ 32*out x=27*x+1 ∧
    head (middle (out x))%4=3 ∧ early x < price (out x)

theorem tight (inv : Inv P) (r : x%16=13) (f : First P (early x)) : Tight x := by
  have h:=PowerSixOrbit.mode inv f (by omega)
  have a:=orient r h
  have t:=last inv a f
  have d:=steps inv a
  have y : out x%2=1 := by unfold out;omega
  have k:=low_head inv y (by unfold out early;omega) f d
  refine ⟨t,y,by unfold out;omega,by unfold out;omega,k,?_⟩
  by_contra! z
  have e : price (out x) ≠ early x := by
    intro eq
    have h:=PowerSixTariff.issued (out x)
    rw [eq] at h
    have l:=PowerSixTariff.special (v:=x) (by omega)
    rcases h with h|⟨_,_,g⟩
    · unfold early out at h
      omega
    rw [l.2] at g
    have w:=PowerSixQuote.positions g (by omega) (by unfold out;omega)
    unfold out at w
    omega
  exact f.differs ((d.trans (label inv _).symm).trans
    (f.prior _ (positive _) (unit _) (lt_of_le_of_ne z e)))

theorem least (inv : Inv P) (one : P 1) (l : PowerSixPair.Lower P u)
    (n : ¬P (6*u+1)) : First P (price u) := by
  have a:=PowerSixTariff.floor u
  have p : 0<u := by
    by_contra! z
    exact n (by rw [show u=0 by omega];exact one)
  exact ⟨by omega,unit u,fun h => n ((label inv _).mp (h.mpr one)),
    fun _ q s d => PowerSixPair.units inv l q s d⟩

theorem limit (inv : Inv P) (one : P 1) (l : Below P v) (d : P (6*x+1) ↔ P (6*out x+1))
    (n : ¬P (6*x+1)) : v ≤ out x := by
  by_contra! w
  exact n (d.mpr (ones inv one l (by omega) (by omega)))

def Kept (v u : ℕ) :=
  v%32≠13 ∧ (u%32=13 → Tight u ∧ v ≤ out u ∧ v < u ∧ 32*v ≤ 27*u+1)

theorem keep (inv : Inv P) (one : P 1) (p : Pair P b k H v u)
    (n : ¬P (6*v+1)) (e : ¬P (6*u+1)) : Kept v u := by
  refine ⟨fun r => n (paid inv one p.ordinary r),?_⟩
  intro a
  have y:=PowerSixQuote.strict (v:=u) (by omega)
    (PowerSixQuote.four (by unfold middle;omega))
    (PowerSixOrbit.unchanged p.primitive) (by unfold early;omega)
  have f:=least inv one p.lower e
  rw [y] at f
  have d:=limit inv one p.ordinary (cross inv a) e
  have h:=tight inv (by omega) f
  have r:=h.2.2.1
  have w:=h.2.2.2.1
  exact ⟨h,d,d.trans_lt r,by omega⟩

#print axioms orient
#print axioms steps
#print axioms cross
#print axioms paid
#print axioms low_head
#print axioms last
#print axioms tight
#print axioms least
#print axioms limit
#print axioms keep
end CollatzConjecture.PowerSixExit
