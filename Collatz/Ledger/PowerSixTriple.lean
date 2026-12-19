import Collatz.Ledger.PowerSixInner

/-!
# Two consecutive comparisons in a tower

For odd m at least one of floor(m/2) and 2m+1 has the label of m.
The number of steps depends on the entire initial string of odd steps.
At a first failure the smaller neighbour is ruled out. Only a forward
comparison with 3u at most m is then needed.
-/
namespace CollatzConjecture.PowerSixTriple
open PowerPairTransfer (Inv)
open PowerSixShort (turn shape)
open PowerBoundaryQuartet (halves)
open PowerSixOrder (Below)
open PowerSixBand (First first)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 65000
set_option maxHeartbeats 75000000

variable {P : ℕ → Prop} {x m u : ℕ}

theorem lift (inv : Inv P) (p : 0 < x) : P (2*x-1) ↔ P (3*x-1) :=
  turn inv (by omega) (by omega)

theorem hit (inv : Inv P) (c : x%4=3) : P (x-1) ↔ P (3*x-1) := by
  have h:=turn inv (x:=(x-1)/2) (y:=(3*x-1)/4) (by omega) (by omega)
  have a : P (x-1) ↔ P ((x-1)/2) := by
    simpa only [show 2*((x-1)/2)=x-1 by omega] using halves inv ((x-1)/2)
  have b : P (3*x-1) ↔ P ((3*x-1)/4) := by
    have g:=(halves inv (2*((3*x-1)/4))).trans (halves inv _)
    rwa [show 2*(2*((3*x-1)/4))=3*x-1 by omega] at g
  exact a.trans (h.trans b.symm)

def Fork (P : ℕ → Prop) (x : ℕ) : Prop :=
  (P (2*x-1) ↔ P (x-1)) ∨ (P (2*x-1) ↔ P (4*x-1))

theorem odd (inv : Inv P) (o : x%2=1) : Fork P x := by
  have a:=lift inv (x:=x) (by omega)
  by_cases e : x%4=3
  · exact .inl (a.trans (hit inv e).symm)
  have b:=lift inv (x:=2*x) (by omega)
  rw [show 2*(2*x)=4*x by omega,show 3*(2*x)=2*(3*x) by omega] at b
  have c:=b.trans (lift inv (by omega))
  exact .inr (a.trans ((hit inv (x:=3*x) (by omega)).trans c.symm))

theorem up (inv : Inv P) (p : 0 < x) (h : Fork P (3*x)) : Fork P (2*x) := by
  have a:=lift inv p
  have b:=lift inv (x:=2*x) (by omega)
  have c:=lift inv (x:=4*x) (by omega)
  rw [show 3*(2*x)=2*(3*x) by omega] at b
  rw [show 2*(4*x)=4*(2*x) by omega,show 3*(4*x)=4*(3*x) by omega] at c
  rcases h with h|h
  · exact .inl (b.trans (h.trans a.symm))
  exact .inr (b.trans (h.trans c.symm))

theorem descend (inv : Inv P) (n : ℕ) (p : 0 < n) :
    ∀ b, b%2=1 → Fork P (b*n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b o
    by_cases e : n%2=1
    · apply odd inv
      rw [Nat.mul_mod,o,e]
    have l:=ih (n/2) (by omega) (by omega) (3*b) (by omega)
    rw [Nat.mul_assoc] at l
    have v:=up inv (Nat.mul_pos (show 0 < b by omega) (show 0 < n/2 by omega)) l
    rwa [mul_left_comm,show 2*(n/2)=n by omega] at v

theorem triple (inv : Inv P) (o : m%2=1) :
    (P m ↔ P (m/2)) ∨ (P m ↔ P (2*m+1)) := by
  have a:=descend inv (m/2+1) (by omega) 1 (by decide)
  rw [one_mul] at a
  unfold Fork at a
  rwa [show 2*(m/2+1)-1=m by omega,show 4*(m/2+1)-1=2*m+1 by omega,
    show m/2+1-1=m/2 by omega] at a

theorem double_bad (inv : Inv P) (h : First P m) : ¬P (2*m+1) := by
  have s:=shape inv h
  have b:=h.high
  rcases triple inv (m:=m) (by omega) with a|a
  · exact False.elim (h.missing (a.mpr (h.earlier _ (by omega) (by omega))))
  exact fun z => h.missing (a.mpr z)

theorem forward (inv : Inv P) (h : First P m) :
    ∃ u, u%2=1 ∧ (m=3*u ∨ m=6*u+1) ∧ P u ∧ ¬P (6*u+1) := by
  have l:=h.high
  rcases shape inv h with s|s
  · refine ⟨m/3,by omega,.inl (by omega),h.earlier _ (by omega) (by omega),?_⟩
    rw [show 6*(m/3)+1=2*m+1 by omega]
    exact double_bad inv h
  refine ⟨m/6,by omega,.inr (by omega),h.earlier _ (by omega) (by omega),?_⟩
  rw [show 6*(m/6)+1=m by omega]
  exact h.missing

theorem interval (inv : Inv P) (one : P 1) (low : Below P u)
    (pos : 0 < x) (lt : x < 3*u) : P x := by
  by_contra z
  obtain ⟨m,t,h⟩:=first one pos z
  obtain ⟨v,o,c,y,n⟩:=forward inv h
  exact n ((low v o (by omega)).mp y)

theorem source (inv : Inv P) (one : P 1) (low : Below P u)
    (pos : 0 < u) : P u := interval inv one low pos (by omega)

theorem previous (inv : Inv P) (one : P 1) (low : Below P u)
    (r : x%12=7) (lt : x < 6*u+1) : P x := by
  have v:=low (x/6) (by omega) (by omega)
  rw [show 6*(x/6)+1=x by omega] at v
  exact v.mp (interval inv one low (by omega) (by omega))

theorem ninth (inv : Inv P) (one : P 1) (low : Below P u)
    (o : u%2=1) (e : 9 ∣ u+1) : P (6*u+1) := by
  obtain ⟨i,g⟩:=e
  obtain ⟨t,rfl⟩ : ∃ t, u=18*t+17 := ⟨u/18,by omega⟩
  apply (PowerSixOrder.fold inv one low).2.mpr
  exact interval inv one low (by omega) (by omega)

#print axioms lift
#print axioms hit
#print axioms odd
#print axioms up
#print axioms descend
#print axioms triple
#print axioms double_bad
#print axioms forward
#print axioms interval
#print axioms source
#print axioms previous
#print axioms ninth
end CollatzConjecture.PowerSixTriple
