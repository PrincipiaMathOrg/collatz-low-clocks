import Collatz.Ledger.PowerPairedPropRoot

/-!
# Exact smaller comparisons when the neighbour of a failed tripling is unpaid

An odd tripling loss can be continued even if its lower neighbour
is absent. This gives either the previous half with opposite labels,
a sixfold loss below one quarter, or an opposed pair below one eighth.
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
open PowerPairedGaps (Opposed at_three)
open PowerRayTernary (oddStep)
open PowerRayUniversal (transport)

def Reversed (s : Data) (t : ℕ) := ¬s.P t ∧ s.P (6*t+1)

theorem small_power (l u : ℕ) : 3^l*u ≤ 4^l*u :=
  Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 3≤4) l)

theorem Break.three (f : Break s a) (p : ¬s.P (3*a/2)) (c : a%4=3) :
    ¬s.P (a/2) ∧ ∃ v, Turn (a/2) v ∧ Reversed s v := by
  have z : Inv s.P:=inv
  have y:=f.low
  have w : ¬s.P (a/2) := by
    intro b
    have h:=(oddStep z (by omega : (a/2)%2=1)).mp b
    apply p
    rwa [show 3*a/2=1+3*(a/2) by omega]
  have g : s.P (2*(a/2)+1) := by rwa [show 2*(a/2)+1=a by omega]
  obtain ⟨v,k⟩:=turn_of_separation z (b:=a/2) (fun t => w (t.mpr g))
  obtain ⟨r,t⟩:=k.labels z
  exact ⟨w,v,k,fun d => w (r.mpr d),t.mp g⟩

theorem Break.one (f : Break s (4*v+1)) (p : ¬s.P (3*(4*v+1)/2)) :
    s.P (1+3*v) ∧ ¬s.P (6*v+1) := by
  have z : Inv s.P:=inv
  have h:=(oddStep z f.odd).mp f.low
  rw [show 1+3*(4*v+1)=2*(2*(1+3*v)) by omega,halves z,halves z] at h
  rw [show 3*(4*v+1)/2=6*v+1 by omega] at p
  exact ⟨h,p⟩

theorem quarter (o : u%2=1) (p : s.P (1+3*(4^l*u))) (n : ¬s.P (6*(4^l*u)+1)) :
    Loss s.P (3^l*u) := by
  have z : Inv s.P:=inv
  have g:=odd_three o l
  rw [show 1+3*(4^l*u)=1+4^l*(3*u) by ring,transport z,
    show 1+3^l*(3*u)=1+3*(3^l*u) by ring,← oddStep z g] at p
  rw [iterate z (2*l),fold] at n
  exact ⟨by omega,p,n⟩

theorem eighth (o : u%2=1) (p : s.P (1+3*(2*4^l*u)))
    (n : ¬s.P (6*(2*4^l*u)+1)) :
    s.P (6*(3^l*u)+1) ∧ ¬s.P (3*(3^l*u)) := by
  have z : Inv s.P:=inv
  have g:=odd_three o l
  rw [show 1+3*(2*4^l*u)=6*(4^l*u)+1 by ring,iterate z (2*l),fold] at p
  rw [show 6*(2*4^l*u)+1=1+4^(l+1)*(3*u) by ring,transport z,
    show 1+3^(l+1)*(3*u)=1+3*(3*(3^l*u)) by ring,
    ← oddStep z (by omega : 3*(3^l*u)%2=1)] at n
  exact ⟨p,n⟩

inductive Smaller (s : Data) (a : ℕ) : Prop where
  | half : a%4=3 → ¬s.P (a/2) → (∃ v, Turn (a/2) v ∧ Reversed s v) → Smaller s a
  | down {l u : ℕ} : u%2=1 → a=4*(4^l*u)+1 → 4*(3^l*u)<a →
      Loss s.P (3^l*u) → Smaller s a
  | other {l u : ℕ} : u%2=1 → a=4*(2*4^l*u)+1 → 8*(3^l*u)<a →
      s.P (6*(3^l*u)+1) → ¬s.P (3*(3^l*u)) →
      (Break s (3^l*u) ∨ Reversed s (3^l*u)) →
      edge s.m s.w ≤ 3*(3^l*u)/2 → Smaller s a

theorem Break.smaller (f : Break s a) (d : U s) (p : ¬s.P (3*a/2)) :
    Smaller s a := by
  have o:=f.odd
  by_cases c : a%4=3
  · obtain ⟨h,k⟩:=f.three p c
    exact .half c h k
  have m:=d.anchor.price.high
  have h:=(f.cost d).1
  obtain ⟨v,rfl⟩ : ∃ v, a=4*v+1 := ⟨a/4,by omega⟩
  obtain ⟨b,y⟩:=f.one p
  obtain ⟨l,u,k,t⟩:=norm (by omega : 0<v)
  have r:=small_power l u
  rcases t with rfl|rfl
  · exact .down k rfl (by omega) (quarter k b y)
  obtain ⟨a,n⟩:=eighth k b y
  have g:=odd_three k l
  have e : Opposed s.P (3^l*u) := ⟨g,.inr ⟨n,a⟩⟩
  refine .other (l:=l) k rfl (by rw [mul_assoc 2]; omega) a n ?_ ?_
  · by_cases w : s.P (3^l*u)
    · exact .inl ⟨g,w,n⟩
    exact .inr ⟨w,a⟩
  by_contra! s₀
  exact n ((e.half d.frame.inv).mpr (one_mod d.frame.inv d.frame.first early (by omega) s₀))

theorem Break.next (f : Break s a) (d : U s) :
    (∃ v, Restart s a v) ∨ (edge s.m s.w≤3*a/2 ∧ Smaller s a) := by
  by_cases w : s.P (3*a/2)
  · exact .inl (PowerPairedPropagation.restart d f.odd f.high w)
  refine .inr ⟨?_,f.smaller d w⟩
  by_contra! p
  have o:=f.odd
  exact w (one_mod d.frame.inv d.frame.first early (by omega) p)

#print axioms small_power
#print axioms Break.three
#print axioms Break.one
#print axioms quarter
#print axioms eighth
#print axioms Break.smaller
#print axioms Break.next
end CollatzConjecture.PowerPairedPropagation
