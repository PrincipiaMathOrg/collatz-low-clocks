import Collatz.Ledger.PowerSixBuyer

/-!
# An algebraic signed comparison at a positive minimum

For most inputs the forward test starts at (m-1)/6 or m/3.
The only extra direction is at m=48t+15 when 2m+1 already succeeds.
There an earlier input supplies the forward test at 54t+17, and its
target is three steps from the source of the reverse test at m.
-/
namespace CollatzConjecture.PowerSixShort
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (halves)
open PowerSixBand (First)
open PowerHitMoment (Quick)
open PowerWindowCenter (moved)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 62000
set_option maxHeartbeats 63000000

variable {P : ℕ → Prop} {m x y t u : ℕ}

def Gap (P : ℕ → Prop) (x : ℕ) := ¬P x ∧ P (2*x+1)

theorem turn (inv : Inv P) (odd : x%2=1) (h : 3*x+1=2*y) : P x ↔ P y := by
  have e:=inv x
  rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega),
    show (3*x+1)/2=y by omega] at e
  exact e

theorem next (inv : Inv P) (g : Gap P x) (odd : x%2=1) (e : 3*x+1=2*y) :
    Gap P y :=
  ⟨fun q => g.1 ((turn inv odd e).mpr q),
    (turn inv (x:=2*x+1) (y:=2*y+1) (by omega) (by omega)).mp g.2⟩

theorem latch (inv : Inv P) (h : First P m) (g : Gap P (2*x)) (p : 0 < x) :
    x%2=0 ∧ 2*m≤x := by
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
  refine ⟨ev,?_⟩
  by_contra! b
  apply no
  rw [show x=2*(x/2) by omega]
  exact (halves inv _).mpr (h.earlier _ (by omega) (by omega))

theorem shape (inv : Inv P) (h : First P m) : m%12=3 ∨ m%12=7 := by
  have l:=h.high
  have p : m%2=1 := by
    by_contra a
    apply h.missing
    rw [show m=2*(m/2) by omega]
    exact (halves inv _).mpr (h.earlier _ (by omega) (by omega))
  have q : m%4=3 := by
    by_contra a
    have w:=turn inv p (y:=2*((3*m+1)/4)) (by omega)
    exact h.missing (w.mpr ((halves inv _).mpr (h.earlier _ (by omega) (by omega))))
  have r : m%3≠2 := by
    intro a
    have w:=turn inv (x:=(2*m-1)/3) (y:=m) (by omega) (by omega)
    exact h.missing (w.mp (h.earlier _ (by omega) (by omega)))
  omega

theorem long (inv : Inv P) (h : First P m) (g : Gap P m) :
    m%16=15 := by
  have r:=shape inv h
  obtain ⟨a,e⟩ : ∃ a, m=4*a+3 := ⟨m/4,by omega⟩
  have g1:=next inv g (y:=6*a+5) (by omega) (by omega)
  have g2:=next inv g1 (y:=9*a+8) (by omega) (by omega)
  have p : a%2=1 := by
    by_contra z
    rw [show 9*a+8=2*(9*(a/2)+4) by omega] at g2
    have := (latch inv h g2 (by omega)).2
    omega
  obtain ⟨b,f⟩ : ∃ b, a=2*b+1 := ⟨a/2,by omega⟩
  have g3:=next inv g2 (y:=27*b+26) (by omega) (by omega)
  by_contra n
  rw [show 27*b+26=2*(27*(b/2)+13) by omega] at g3
  have := (latch inv h g3 (by omega)).2
  omega

theorem rail (inv : Inv P) (t : ℕ) :
    P (6*(48*t+15)+1) ↔ P (6*(54*t+17)+1) := by
  have a:=turn inv (x:=6*(48*t+15)+1) (y:=432*t+137) (by omega) (by omega)
  have b:=turn inv (x:=432*t+137) (y:=2*(6*(54*t+17)+1)) (by omega) (by omega)
  exact a.trans (b.trans (halves inv _))

theorem feeder (inv : Inv P) (h : First P (48*t+15)) : P (54*t+17) := by
  have a:=turn inv (x:=36*t+11) (y:=54*t+17) (by omega) (by omega)
  exact a.mp (h.earlier _ (by omega) (by omega))

def Loss (P : ℕ → Prop) (m : ℕ) : Prop :=
  (∃ u, u%2=1 ∧ (6*u+1=m ∨ 3*u=m) ∧ P u ∧ ¬P (6*u+1)) ∨
  (∃ t, m=48*t+15 ∧ P (2*m+1) ∧
    ((P (54*t+17) ∧ ¬P (6*(54*t+17)+1)) ∨ (P (6*m+1) ∧ ¬P m)))

theorem at_first (inv : Inv P) (h : First P m) : Loss P m := by
  have p:=h.high
  rcases shape inv h with a|a
  · by_cases q : P (2*m+1)
    · have r:=long inv h ⟨h.missing,q⟩
      obtain ⟨t,e⟩ : ∃ t, m=48*t+15 := ⟨m/48,by omega⟩
      refine .inr ⟨t,e,q,?_⟩
      subst m
      by_cases s : P (6*(48*t+15)+1)
      · exact .inr ⟨s,h.missing⟩
      exact .inl ⟨feeder inv h,fun k => s ((rail inv t).mpr k)⟩
    refine .inl ⟨m/3,by omega,.inr (by omega),h.earlier _ (by omega) (by omega),?_⟩
    rwa [show 6*(m/3)+1=2*m+1 by omega]
  refine .inl ⟨m/6,by omega,.inl (by omega),h.earlier _ (by omega) (by omega),?_⟩
  rw [show 6*(m/6)+1=m by omega]
  exact h.missing

theorem stay (inv : Inv P) (h : First P m) (p : 0 < x) (q : ¬P x) :
    ∀ i, m ≤ shortcutStep^[i] x := by
  intro i
  by_contra! l
  exact q ((moved inv _ _).mpr (h.earlier _ (PowerHitMoment.pos p i) l))

theorem slow (inv : Inv P) (h : First P m) (p : 0 < x) (q : ¬P x)
    (bd : x < 7*m) : ¬Quick 7 x := by
  rintro ⟨i,z,e,_,a,_⟩
  have j:=stay inv h p q i
  rw [e] at j
  omega

def Forward (P : ℕ → Prop) (m u : ℕ) :=
  u%2=1 ∧ 8*u≤9*m+1 ∧ ¬Quick 7 (6*u+1) ∧
    (∀ i, m ≤ shortcutStep^[i] (6*u+1)) ∧ P u ∧ ¬P (6*u+1)

def Reverse (P : ℕ → Prop) (m : ℕ) :=
  m%48=15 ∧ P (2*m+1) ∧ ¬Quick 7 m ∧
    (∀ i, m ≤ shortcutStep^[i] m) ∧ P (6*m+1) ∧ ¬P m

theorem signed (inv : Inv P) (h : First P m) :
    (∃ u, Forward P m u) ∨ Reverse P m := by
  have s (u : ℕ) (o : u%2=1) (b : 8*u≤9*m+1) (r : 6*u+1 < 7*m)
      (a : P u) (q : ¬P (6*u+1)) : Forward P m u :=
    ⟨o,b,slow inv h (by omega) q r,stay inv h (by omega) q,a,q⟩
  have p:=h.high
  rcases at_first inv h with ⟨u,o,g,a,q⟩|⟨t,e,f,⟨a,q⟩|⟨a,q⟩⟩
  · exact .inl ⟨u,s _ o (by omega) (by omega) a q⟩
  · exact .inl ⟨54*t+17,s _ (by omega) (by omega) (by omega) a q⟩
  exact .inr ⟨by omega,f,slow inv h (by omega) q (by omega),stay inv h (by omega) q,a,q⟩

#print axioms turn
#print axioms next
#print axioms latch
#print axioms shape
#print axioms long
#print axioms rail
#print axioms feeder
#print axioms at_first
#print axioms stay
#print axioms slow
#print axioms signed
end CollatzConjecture.PowerSixShort
