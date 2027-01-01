import Collatz.Ledger.PowerPairedPropOrbit

/-!
# Restarting a comparison at a rejected odd multiple of three

Whenever the lower neighbour is paid, the odd multiple of three
provides a new loss with *no* predecessor. This also applies at
the first omission itself when it is divisible by three.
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

set_option maxHeartbeats 5800000
set_option maxRecDepth 64000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


open PowerPairedUnit (one_mod edge)
open PowerPairedGaps (Opposed)

structure Turn (b v : ℕ) : Prop where
  data : ∃ h z, b+1=2^h*z ∧ 3^h*z=4*v+1

theorem Turn.clocks (e : Turn b v) :
    ∃ h, shortcutStep^[h+2] b=v ∧ shortcutStep^[h+2] (2*b+1)=6*v+1 := by
  obtain ⟨h,z,g,y⟩:=e.data
  exact ⟨h,hinge g y⟩

theorem Turn.labels (e : Turn b v) (p : Inv P) :
    (P b ↔ P v) ∧ (P (2*b+1) ↔ P (6*v+1)) := by
  obtain ⟨h,a,c⟩:=e.clocks
  rw [iterate p (h+2) b,a,iterate p (h+2) (2*b+1),c]
  simp

theorem turn_of_separation (i : Inv P) (p : ¬(P b ↔ P (2*b+1))) :
    ∃ v, Turn b v := by
  obtain ⟨h,z,w,a⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : b+1≠0)
  have y:=odd_three (Nat.odd_iff.mp w) h
  have c : 3^h*z%4≠3 := by
    intro t
    have q : Exit (b+1):=⟨h,z,a,t⟩
    have r:=q.free i
    rw [show 2*(b+1)-1=2*b+1 by omega,Nat.add_sub_cancel] at r
    exact p r.symm
  exact ⟨(3^h*z)/4,⟨h,z,a,by omega⟩⟩

theorem Turn.root (e : Turn b v) (g : b%3=1) :
    Depth v 0 ∧ ∀ t l u h z, ¬Pass t v l u h z := by
  obtain ⟨h,z,p,c⟩:=e.data
  have a : z%3≠0 := by
    intro m
    obtain ⟨k,d⟩:=Nat.dvd_of_mod_eq_zero m
    rw [d,show 2^h*(3*k)=3*(2^h*k) by ring] at p
    omega
  have u₀ : v%3≠0 := by
    cases h with
    | zero => rw [pow_zero,one_mul] at p c; omega
    | succ h => rw [pow_succ',mul_assoc] at c; omega
  have n : ∀ t l u k r, ¬Pass t v l u k r := by
    intro t l u k r j
    have w:=j.down
    have r₀ : r%3≠0 := by
      intro m
      obtain ⟨b,d⟩:=Nat.dvd_of_mod_eq_zero m
      rw [d,show 2^k*(3*b)=3*(2^k*b) by ring] at w
      omega
    obtain ⟨rfl,rfl⟩:=strip a r₀ (c.trans j.exit.symm)
    omega
  refine ⟨.base u₀ ?_,n⟩
  rintro t ⟨_,l,u,k,r,j⟩
  exact n t l u k r j

/-- Both signs in the same tree and the actual common upper trajectory. -/
structure Restart (s : Data) (a v : ℕ) : Prop where
  turn : Turn (3*a/2) v
  depth : Depth v 0
  loss : Loss s.P v
  common : ∃ n, shortcutStep^[n] (3*a)=6*v+1

theorem restart (d : U s) (o : a%2=1) (f : ¬s.P (3*a)) (k : s.P (3*a/2)) :
    ∃ v, Restart s a v := by
  have r : 2*(3*a/2)+1=3*a := by omega
  obtain ⟨v,h⟩:=turn_of_separation d.frame.inv (b:=3*a/2)
    (fun e => f (r ▸ e.mp k))
  obtain ⟨t,c⟩:=h.labels d.frame.inv
  obtain ⟨n,_,w⟩:=h.clocks
  rw [r] at c w
  have b : ¬s.P (6*v+1) := fun p => f (c.mpr p)
  have h₀:=d.hi
  have v₀ : 0<v := by
    by_contra! z
    exact b (d.frame.first.earlier _ (by omega) (by omega))
  exact ⟨v,h,(h.root (by omega)).1,⟨v₀,t.mp k,b⟩,n+2,w⟩

theorem Break.restart (e : Break s a) (d : U s) (p : 3*a/2<edge s.m s.w) :
    ∃ v, Restart s a v := by
  have o:=e.odd
  exact PowerPairedPropagation.restart d o e.high
    (one_mod d.frame.inv d.frame.first early (by omega) p)

theorem Restart.stop (e : Restart s a v) : ¬Cover s v := fun y => y.close e.loss

theorem Restart.bounded (e : Restart s a v) (b : Bounded (3*a)) : Jam s v := by
  obtain ⟨n,c⟩:=e.common
  obtain ⟨M,w⟩:=b
  apply PowerPairedPropagation.bounded e.loss e.depth
  refine ⟨M,fun k => ?_⟩
  have h:=w (k+n)
  rwa [Function.iterate_add_apply,c] at h

theorem at_minimum (d : U s) (a₀ : s.m=3*a) :
    Break s a ∧ ∃ v, Restart s a v := by
  have h:=d.frame.first
  have o:=PowerSixShort.shape d.frame.inv h
  have k:=d.hi
  have m:=h.missing
  rw [a₀] at m
  exact ⟨⟨by omega,h.earlier _ (by omega) (by omega),m⟩,
    restart d (by omega) m (h.earlier _ (by omega) (by omega))⟩

#print axioms Turn.clocks
#print axioms Turn.labels
#print axioms turn_of_separation
#print axioms Turn.root
#print axioms restart
#print axioms Break.restart
#print axioms Restart.stop
#print axioms Restart.bounded
#print axioms at_minimum
end CollatzConjecture.PowerPairedPropagation
