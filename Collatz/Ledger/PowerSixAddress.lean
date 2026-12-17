import Collatz.Ledger.PowerSixBoth

/-!
# The tripling address of a least unit and of an actual buyer

Both modes of a first missing unit give a comparison of x with 3x,
x = 5 modulo 8. This is Q at b = (3x+1)/4. That b is even and 1
modulo 3, but the stronger mod 9 guard must be checked separately.
Every actual buyer in the three reductions has b = 10 modulo 72.
-/
namespace CollatzConjecture.PowerSixAddress
open PowerPairTransfer (Inv)
open PowerSixOrbit (Primitive middle early head right left earlier)
open PowerSixTariff (price label)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open Row314UnitCore (First)
open ThreeLowPairRank (Q)
set_option maxRecDepth 65000
set_option maxHeartbeats 85000000

variable {P : ℕ → Prop} {x b a m u : ℕ}

def source (b : ℕ) := (4*b-1)/3
def gate (x : ℕ) := (3*x+1)/4

theorem lower (inv : Inv P) (r : x%8=5) : P x ↔ P (gate x) :=
  (turn inv (y:=2*gate x) (by omega) (by unfold gate;omega)).trans (halves inv _)

theorem upper (inv : Inv P) (r : x%8=5) : P (3*x) ↔ P (9*gate x-1) :=
  (earlier inv (by omega)).trans (turn inv (by unfold early;omega)
    (by unfold early gate;omega))

theorem compare (inv : Inv P) (r : x%8=5) :
    Q P (gate x) ↔ (P x ↔ P (3*x)) :=
  iff_congr (lower inv r).symm (upper inv r).symm

theorem four (s : 0 < a) : head (4*a)=9*head a := by
  rw [head,dite_eq_left (by omega),show 4*a/2=2*a by omega,
    head,dite_eq_left (by omega),show 2*a/2=a by omega]
  omega

theorem loft (o : u%2=1) : head (middle (4*u+1))=9*head (middle u) := by
  rw [show middle (4*u+1)=4*middle u by unfold middle;omega]
  exact four (by unfold middle;omega)

theorem low_mode (inv : Inv P) (o : u%2=1) (f : First P (6*u+1)) :
    head (middle u)%4=3 := by
  have h:=PowerSixOrbit.odd (a:=middle u) (by unfold middle;omega)
  by_contra! z
  have w:=(right inv o (by omega)).symm.trans (earlier inv o)
  exact f.differs (w.trans (f.prior _ (by unfold early;omega)
    (by unfold early;omega) (by unfold early;omega)))

theorem companion (inv : Inv P) (o : u%2=1) (h : head (middle u)%4=3) :
    P (3*(4*u+1)) ↔ P (6*u+1) := by
  have l:=left inv (v:=4*u+1) (by omega) (by rw [loft o];omega)
  rwa [show middle (4*u+1)-1=6*u+1 by unfold middle;omega] at l

theorem index (inv : Inv P) (f : First P m) :
    ∃ x, x%8=5 ∧ (P (3*x) ↔ P m) ∧
      ((head (middle x)%4=3 ∧ m=2*gate x-1) ∨
       (head (middle x)%4=1 ∧ m=6*gate x-1)) := by
  rcases PowerSixOrbit.choices inv f with e|e
  · obtain ⟨u,rfl⟩ : ∃ u, m=6*u+1 := ⟨m/6,by omega⟩
    have o : u%2=1 := by omega
    have h:=low_mode inv o f
    exact ⟨4*u+1,by omega,companion inv o h,.inl ⟨by rw [loft o];omega,by unfold gate;omega⟩⟩
  obtain ⟨o,q⟩:=PowerSixTariff.decode e
  have l:=PowerSixOrbit.mode inv (show First P (early (PowerSixTariff.index m)) by rwa [← q]) o
  refine ⟨PowerSixTariff.index m,o,?_,.inr ⟨l,?_⟩⟩
  · exact (earlier inv (by omega)).trans (by rw [← q])
  unfold gate
  unfold early at q
  omega

theorem first (inv : Inv P) (f : First P m) :
    ∃ x, x%8=5 ∧ gate x%6=4 ∧ (m=2*gate x-1 ∨ m=6*gate x-1) ∧
      (P (gate x) ↔ P 1) ∧ (P x ↔ P 1) ∧ (P (3*x) ↔ P m) ∧ ¬Q P (gate x) := by
  obtain ⟨x,o,l,h⟩:=index inv f
  have e : m=2*gate x-1 ∨ m=6*gate x-1 := h.imp And.right And.right
  have r : gate x%6=4 := by unfold gate;omega
  have p:=f.prior (gate x) (by omega) (by omega) (by omega)
  have d:=(lower inv o).trans p
  exact ⟨x,o,r,e,p,d,l,fun a => f.differs
    (l.symm.trans (((compare inv o).mp a).symm.trans d))⟩

theorem direct (q : b%72=10) : source b%96=13 ∧ gate (source b)=b := by
  unfold source gate
  omega

theorem inverse (q : x%96=13) : gate x%72=10 ∧ source (gate x)=x := by
  unfold source gate
  omega

theorem tagged (q : x%96=13) :
    Primitive x ∧ price x=6*gate x-1 ∧ price x=early x := by
  have p : Primitive x := by unfold Primitive;omega
  have e:=PowerSixQuote.strict (v:=x) (by omega)
    (PowerSixQuote.four (by unfold middle;omega)) (PowerSixOrbit.unchanged p)
    (by unfold early;omega)
  exact ⟨p,by rw [e];unfold gate early;omega,e⟩

theorem cost (q : b%72=10) : Primitive (source b) ∧ price (source b)=6*b-1 := by
  obtain ⟨o,e⟩:=direct q
  exact ⟨(tagged o).1,by rw [(tagged o).2.1,e]⟩

theorem arms (inv : Inv P) (q : b%72=10) :
    (P b ↔ P (source b)) ∧ (P (9*b-1) ↔ P (6*source b+1)) := by
  obtain ⟨o,e⟩:=direct q
  have a:=(lower inv (x:=source b) (by omega)).symm
  have w:=(upper inv (x:=source b) (by omega)).symm
  rw [e] at a w
  exact ⟨a,w.trans (right inv (by omega) (PowerSixQuote.four (by unfold middle;omega)))⟩

theorem exact_call (inv : Inv P) (q : b%72=10) :
    Q P b ↔ (P (source b) ↔ P (6*source b+1)) :=
  iff_congr (arms inv q).1 (arms inv q).2

#print axioms lower
#print axioms upper
#print axioms compare
#print axioms four
#print axioms loft
#print axioms low_mode
#print axioms companion
#print axioms index
#print axioms first
#print axioms direct
#print axioms inverse
#print axioms tagged
#print axioms cost
#print axioms arms
#print axioms exact_call
end CollatzConjecture.PowerSixAddress
