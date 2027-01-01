import Collatz.Ledger.PowerSixPrice

/-!
# An inner order on the physical sixfold index

Only a restricted reverse test is needed at the current index. Every
previous agreement can be used in both directions. An exact inverse
of the three-step shift removes two residue classes and exposes a
boundary case in the third.
-/
namespace CollatzConjecture.PowerSixOrder
open PowerPairTransfer (Inv)
open PowerSixBand (First first)
open PowerSixShort (Gap turn signed)
open PowerBoundaryQuartet (halves)
open PowerWindowCenter (moved)
open PowerHitMoment (Quick)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 66000
set_option maxHeartbeats 78000000

variable {P : ℕ → Prop} {m x y t u v : ℕ}

def Below (P : ℕ → Prop) (u : ℕ) : Prop :=
  ∀ v, v%2=1 → v < u → (P v ↔ P (6*v+1))

def Paid (P : ℕ → Prop) (u : ℕ) : Prop :=
  (P u → P (6*u+1)) ∧ (u%48=15 → P (2*u+1) → P (6*u+1) → P u)

theorem interval (inv : Inv P) (one : P 1) (low : Below P u)
    (pos : 0 < x) (small : 9*x+1 < 8*u) : P x := by
  by_contra a
  obtain ⟨m,t,h⟩:=first one pos a
  rcases signed inv h with ⟨v,o,b,_,_,l,r⟩|⟨s,_,_,_,l,r⟩
  · exact r ((low v o (by omega)).mp l)
  exact r ((low m (by omega) (by omega)).mpr l)

theorem touch (inv : Inv P) (one : P 1) (low : Below P u)
    (p : 0 < y) (meet : ∃ i j, shortcutStep^[i] x=shortcutStep^[j] y)
    (a : 9*y+1 < 8*u) : P x := by
  obtain ⟨i,j,e⟩:=meet
  apply (moved inv _ i).mpr
  rw [e]
  exact (moved inv _ j).mp (interval inv one low p a)

theorem survives (inv : Inv P) (one : P 1) (low : Below P u)
    (p : 0 < x) (miss : ¬P x) (i : ℕ) :
    8*u ≤ 9*shortcutStep^[i] x+1 := by
  by_contra! h
  exact miss ((moved inv _ i).mpr (interval inv one low (PowerHitMoment.pos p i) h))

theorem gap_bound (inv : Inv P) (one : P 1) (low : Below P u)
    (p : 0 < x) (g : Gap P (2*x)) : 16*u ≤ 9*x+2 := by
  have no : ¬P x := fun q => g.1 ((halves inv _).mpr q)
  have yes : P (3*x+1) := by
    have j:=turn inv (x:=2*(2*x)+1) (y:=2*(3*x+1)) (by omega) (by omega)
    exact (halves inv _).mp (j.mp g.2)
  have ev : x%2=0 := by
    by_contra e
    have j:=turn inv (x:=x) (y:=(3*x+1)/2) (by omega) (by omega)
    apply no
    apply j.mpr
    apply (halves inv _).mp
    rwa [show 2*((3*x+1)/2)=3*x+1 by omega]
  by_contra! b
  apply no
  rw [show x=2*(x/2) by omega]
  exact (halves inv _).mpr (interval inv one low (by omega) (by omega))

theorem fallback (inv : Inv P) (one : P 1) (low : Below P u)
    (o : u%2=1) (miss : ¬P u) : u%48=15 ∧ P (2*u+1) := by
  have l : 1 < u := by
    by_contra! g
    rw [show u=1 by omega] at miss
    exact miss one
  have h : u%4=3 := by
    by_contra e
    have b:=turn inv o (y:=2*((3*u+1)/4)) (by omega)
    exact miss (b.mpr ((halves inv _).mpr (interval inv one low (by omega) (by omega))))
  have r : u%3≠2 := by
    intro q
    have a:=turn inv (x:=(2*u-1)/3) (y:=u) (by omega) (by omega)
    exact miss (a.mp (interval inv one low (by omega) (by omega)))
  have s : u%12=3 := by
    by_contra j
    have q : u%12=3 ∨ u%12=7 := by omega
    have b:=q.resolve_left j
    have a:=low (u/6) (by omega) (by omega)
    rw [show 6*(u/6)+1=u by omega] at a
    exact miss (a.mp (interval inv one low (by omega) (by omega)))
  have f : P (2*u+1) := by
    have a:=low (u/3) (by omega) (by omega)
    rw [show 6*(u/3)+1=2*u+1 by omega] at a
    exact a.mp (interval inv one low (by omega) (by omega))
  have g : Gap P u := ⟨miss,f⟩
  obtain ⟨a,e⟩ : ∃ a, u=4*a+3 := ⟨u/4,by omega⟩
  have g1:=PowerSixShort.next inv g (y:=6*a+5) (by omega) (by omega)
  have g2:=PowerSixShort.next inv g1 (y:=9*a+8) (by omega) (by omega)
  have p : a%2=1 := by
    by_contra z
    rw [show 9*a+8=2*(9*(a/2)+4) by omega] at g2
    have b:=gap_bound inv one low (by omega) g2
    omega
  obtain ⟨b,j⟩ : ∃ b, a=2*b+1 := ⟨a/2,by omega⟩
  have g3:=PowerSixShort.next inv g2 (y:=27*b+26) (by omega) (by omega)
  refine ⟨?_,f⟩
  by_contra z
  rw [show 27*b+26=2*(27*(b/2)+13) by omega] at g3
  have l':=gap_bound inv one low (by omega) g3
  have r' : 39 ≤ u := by omega
  omega

theorem upgrade (inv : Inv P) (one : P 1) (low : Below P u) (o : u%2=1)
    (p : Paid P u) : P u ↔ P (6*u+1) := by
  refine ⟨p.1,?_⟩
  intro g
  by_contra h
  obtain ⟨r,f⟩:=fallback inv one low o h
  exact h (p.2 r f g)

theorem shift (inv : Inv P) (t : ℕ) :
    P (6*(16*t+15)+1) ↔ P (6*(18*t+17)+1) := by
  have a:=turn inv (x:=6*(16*t+15)+1) (y:=144*t+137) (by omega) (by omega)
  have b:=turn inv (x:=144*t+137) (y:=2*(6*(18*t+17)+1)) (by omega) (by omega)
  exact a.trans (b.trans (halves inv _))

theorem fold (inv : Inv P) (one : P 1) (low : Below P (18*t+17)) :
    P (18*t+17) ∧ (P (6*(18*t+17)+1) ↔ P (16*t+15)) := by
  have a:=turn inv (x:=12*t+11) (y:=18*t+17) (by omega) (by omega)
  exact ⟨a.mp (interval inv one low (by omega) (by omega)),
    ((low _ (by omega) (by omega)).trans (shift inv t)).symm⟩

theorem boundary (inv : Inv P) (one : P 1) (low : Below P (18*t+17))
    (miss : ¬P (6*(18*t+17)+1)) :
    t%3=0 ∧ First P (16*t+15) ∧ P (2*(16*t+15)+1) ∧ ¬P (6*(16*t+15)+1) := by
  have h : ¬P (16*t+15) := fun y => miss ((fold inv one low).2.mpr y)
  have l : Below P (16*t+15) := fun j o b => low j o (by omega)
  obtain ⟨r,f⟩:=fallback inv one l (by omega) h
  refine ⟨by omega,⟨by omega,h,?_⟩,f,fun a => miss ((shift inv t).mp a)⟩
  exact fun y p b => interval inv one low p (by omega)

theorem free (inv : Inv P) (one : P 1) (low : Below P u)
    (r : u%54=35 ∨ u%54=53) : P u ↔ P (6*u+1) := by
  obtain ⟨t,e⟩ : ∃ t, u=18*t+17 := ⟨u/18,by omega⟩
  subst u
  apply iff_of_true (fold inv one low).1
  by_contra a
  have:=(boundary inv one low a).1
  omega

#print axioms interval
#print axioms touch
#print axioms survives
#print axioms gap_bound
#print axioms fallback
#print axioms upgrade
#print axioms shift
#print axioms fold
#print axioms boundary
#print axioms free
end CollatzConjecture.PowerSixOrder
