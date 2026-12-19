import Collatz.Ledger.PowerPairedFiveGrade
import Collatz.Ledger.PowerPairedClockContact

/-!
# What remains if the minus-one column comes first

All three negative-five comparison labels are then available.
This prevents an ordinary meeting at the J arm, without a bound
on its individual B index. The opposite parity produces two
upper payments at a rejected trit.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}

open PowerPairedGaps (Common Opposed at_three)
open PowerAdjacentRules (adjacent core)
open PowerAdjacentWalk (Zone In)

structure PaidPanel (s : Data) (t k : ℕ) : Prop extends FirstColumn s t k where
  deep : 40≤k
  panels : ∀ i, 1 ≤ i → i ≤ k → FivePanel s.P (3^i*toll t)

theorem PaidPanel.labels (f : PaidPanel s t k) :
    s.P (16*t-1) ∧ s.P (18*t+1) ∧ s.P (9*t+1) ∧ ¬s.P (9*t+2) := by
  have p:=f.pos
  have h:=f.panels k (by have := f.deep;omega) le_rfl
  rw [← f.scale] at h
  have i : Inv s.P:=inv
  obtain ⟨a,b,c⟩:=h
  rw [←ten_clock i (by omega : 3≤4*t+1),
    show 4*(4*t+1)-5=16*t-1 by omega] at a
  rw [show 9*(4*t+1)-7=2*(18*t+1) by omega,halves i] at b
  rw [show 9*(4*t+1)-5=2*(2*(9*t+1)) by omega,halves i,halves i] at c
  have g:=f.high
  rw [i (6*t+1),nine] at g
  exact ⟨a,b,c,g⟩

theorem PaidPanel.apart (f : PaidPanel s t k) :
    ¬Common (9*t+1) (9*t+2) ∧ t%64≠37 := by
  obtain ⟨_,_,p,b⟩:=f.labels
  have no : ¬Common (9*t+1) (9*t+2) := fun g => b ((g.labels inv).mp p)
  exact ⟨no,fun h => no ⟨6,6,meet_37 h⟩⟩

theorem PaidPanel.odd (f : PaidPanel s t k) (o : u%2=1) (e : t=4^l*u) :
    s.P (3*(3^l*u)) ∧ ¬s.P (6*(3^l*u)+1) ∧ s.P (18*(3^l*u)+1) ∧
    ¬Exit (3*(3^l*u)+1) ∧
    (s.P (3^l*u) → ¬Earlier s.m s.w s.u s.c (3^l*u)) := by
  obtain ⟨_,p,b,_⟩:=f.labels
  have i : Inv s.P:=inv
  rw [e,show 9*(4^l*u)+1=1+4^l*(9*u) by ring,at_three i o] at b
  rw [e,show 18*(4^l*u)+1=1+4^l*(18*u) by ring,PowerRayUniversal.transport i,
    show 1+3^l*(18*u)=18*(3^l*u)+1 by ring] at p
  have h : Loss s.P (4^l*u) := e ▸ f.toLoss
  have x := h.one i
  have z₀ : Opposed s.P (3^l*u) := ⟨odd_three o l,.inl ⟨b,x⟩⟩
  exact ⟨b,x,p,z₀.stop i,fun u₀ g => x (.join z₀.odd g u₀ b)⟩

structure ReverseTrit (s : Data) (w : ℕ) : Prop where
  odd : w%2=1
  bad : ¬s.P (3*w)
  upper : s.P (9*w)
  next : s.P (18*w+1)

theorem PaidPanel.even (f : PaidPanel s t k) (o : u%2=1) (e : t=2*4^l*u) :
    ReverseTrit s (3^l*u) := by
  obtain ⟨_,p,b,_⟩:=f.labels
  have i : Inv s.P:=inv
  rw [e,show 9*(2*4^l*u)+1=1+4^l*(18*u) by ring,PowerRayUniversal.transport i,
    show 1+3^l*(18*u)=18*(3^l*u)+1 by ring] at b
  rw [e,show 18*(2*4^l*u)+1=1+4^(l+1)*(9*u) by ring,at_three i o,
    show 3*(3^(l+1)*u)=9*(3^l*u) by ring] at p
  have h : Loss s.P (2*4^l*u) := e ▸ f.toLoss
  exact ⟨odd_three o l,h.two i o,p,b⟩

theorem ReverseTrit.bound (f : ReverseTrit s w) (d : U s) :
    s.m ≤ 3*w ∧ (3 ∣ w → 3*s.z ≤ w) ∧
    (w%4=1 → ∃ c : Zone, In c ((27*w+1)/4) ∧ s.t (c,false) ≤ (27*w+1)/4) := by
  have o:=f.odd
  have a:=f.upper
  refine ⟨le_of_not_gt (fun lt => f.bad (d.frame.first.earlier _ (by omega) lt)),?_,?_⟩
  · rintro ⟨v,hv⟩
    by_contra! small
    apply f.bad
    rw [show 3*w=9*v by omega]
    rw [show 9*w=27*v by omega] at a
    exact .walk a (.base (.down (by omega) (by omega) .seed))
  intro h
  let b:=(27*w+1)/4
  have u : b%9=7 := by unfold b;omega
  obtain ⟨c,p⟩:=PowerAdjacentRules.zone u
  refine ⟨c,p,?_⟩
  change s.t (c,false) ≤ b
  by_contra! small
  have e : core b=3*w := by unfold core b;omega
  obtain ⟨x,y⟩:=adjacent d.frame.inv u
  rw [e] at x y
  rw [show 9*w=3*(3*w) by omega] at a
  exact f.bad (x.mp (.walk (y.mpr a) (.step (r:=(c,false)) small p (.base .seed) .seed)))

theorem first_alternative (d : U s) (g : Reverse s q) :
    ∃ t k r n, FirstColumn s t k ∧ FirstFive s r n ∧ r≤q ∧
      (((r < toll t ∨ (r=toll t ∧ n≤k)) ∧ FiveRow s.P (3^n*r)) ∨
       ((toll t < r ∨ (r=toll t ∧ k<n)) ∧ PaidPanel s t k)) := by
  obtain ⟨t,k,r,n,f,m,c⟩:=joint_minima d g
  refine ⟨t,k,r,n,f,m,c,?_⟩
  rcases show (r < toll t ∨ (r=toll t ∧ n≤k)) ∨ (toll t < r ∨ (r=toll t ∧ k<n))
      by omega with a|a
  · exact .inl ⟨a,m.row d f a⟩
  have v:=m.column d f a
  exact .inr ⟨a,⟨f,v.1,v.2⟩⟩

theorem first_of_contact (g : FirstFive s r n) (f : FirstColumn s t k) (d : U s)
    (b : Common (9*t+1) (9*t+2)) :
    (r < toll t ∨ (r=toll t ∧ n≤k)) ∧ FiveRow s.P (3^n*r) := by
  have p : r < toll t ∨ (r=toll t ∧ n≤k) := by
    by_contra no
    have v:=g.column d f (by omega)
    exact (show PaidPanel s t k from ⟨f,v.1,v.2⟩).apart.1 b
  exact ⟨p,g.row d f p⟩

#print axioms PaidPanel.labels
#print axioms PaidPanel.apart
#print axioms PaidPanel.odd
#print axioms PaidPanel.even
#print axioms ReverseTrit.bound
#print axioms first_alternative
#print axioms first_of_contact
end CollatzConjecture.PowerPairedPropagation
