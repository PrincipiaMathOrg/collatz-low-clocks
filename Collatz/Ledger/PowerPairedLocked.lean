import Collatz.Ledger.PowerPairedReturn

/-!
# Matched clocks at the exits of a halving run

This is the timed form of the fork in PowerSixTriple. The two
neighbours are at different distances. After shifting by the
halvings at the exits, all the comparisons are synchronous.
-/
namespace CollatzConjecture.PowerPairedClock
set_option maxHeartbeats 3800000
set_option maxRecDepth 65000

variable {a b x y z u v w j k p q : ℕ}

def Sync (x y : ℕ) := ∃ p, shortcutStep^[p] x=shortcutStep^[p] y ∧ 2<shortcutStep^[p] x

theorem Sync.left (s : Sync x y) (r : shortcutStep a=x) (t : shortcutStep b=y) :
    Sync a b := by
  obtain ⟨p,e,l⟩:=s
  refine ⟨p+1,?_⟩
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply shortcutStep p b,r,t]
  exact ⟨e,l⟩

theorem Sync.base (e : x=y) (l : 2<x) : Sync x y := ⟨0,e,l⟩

/-- Split the pair of towers before testing the residue at the root. -/
def TimedFork (x : ℕ) :=
  Sync (shortcutStep (2*x-1)) (x-1) ∨ Sync (2*x-1) (shortcutStep (4*x-1))

theorem root (l : 7≤x) (o : x%2=1) : TimedFork x := by
  have a:=odd (x:=2*x-1) (y:=3*x-1) (by omega) (by omega)
  by_cases e : x%4=3
  · left
    rw [a]
    obtain ⟨s,r⟩:=fork (x:=3*x-1) (y:=x-1) (by omega) (by omega) e
    exact ⟨2,s,by omega⟩
  right
  have b:=odd (x:=4*x-1) (y:=6*x-1) (by omega) (by omega)
  have c:=odd (x:=6*x-1) (y:=9*x-1) (by omega) (by omega)
  rw [b]
  apply Sync.left (x:=3*x-1) (y:=9*x-1) _ a c
  obtain ⟨s,r⟩:=fork (x:=9*x-1) (y:=3*x-1) (z:=3*x) (by omega) (by omega) (by omega)
  exact ⟨2,s.symm,by omega⟩

theorem rise (l : 0<x) (h : TimedFork (3*x)) : TimedFork (2*x) := by
  have a:=odd (x:=2*x-1) (y:=3*x-1) (by omega) (by omega)
  have b:=odd (x:=2*(2*x)-1) (y:=2*(3*x)-1) (by omega) (by omega)
  have c:=odd (x:=4*(2*x)-1) (y:=4*(3*x)-1) (by omega) (by omega)
  rcases h with h|h
  · left
    rw [b]
    exact h.left rfl a
  right
  rw [c]
  exact h.left b rfl

theorem all_forks (n : ℕ) (p : 0<n) :
    ∀ b, b%2=1 → 7≤b*n → TimedFork (b*n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b o l
    by_cases e : n%2=1
    · apply root l
      rw [Nat.mul_mod,o,e]
    have e₁ : b*n=2*(b*(n/2)) := by
      rw [mul_left_comm,show 2*(n/2)=n by omega]
    have e₂ : (3*b)*(n/2)=3*(b*(n/2)) := by ring
    have r:=ih (n/2) (by omega) (by omega) (3*b) (by omega) (by omega)
    rw [e₂] at r
    rw [e₁]
    exact rise (by omega) r

theorem exits_one (l : 27≤z) (e : z=3*u) (o : z%4=1) :
    Sync (z+1) (z+2) ∨ (Sync (z+1) (u-1) ∧ Sync (z+1) (z-1)) := by
  let x:=(z+3)/4
  have r : z+3=4*x := by unfold x;omega
  have f:=all_forks x (by omega) 1 (by decide) (by omega)
  rw [one_mul] at f
  have a:=even (x:=z+1) (y:=2*x-1) (by omega)
  rcases f with f|f
  · right
    have b:=even (x:=z-1) (y:=2*(x-1)) (by omega)
    have c:=even (x:=2*(x-1)) (y:=x-1) rfl
    have d:=even (x:=u-1) (y:=(u-1)/2) (by omega)
    have g:=odd (x:=(u-1)/2) (y:=x-1) (by omega) (by omega)
    exact ⟨(f.left rfl g).left a d,(f.left rfl c).left a b⟩
  left
  rw [show z+2=4*x-1 by omega]
  exact f.left a rfl

theorem exits_three (l : 27≤z) (o : z%8=3) : Sync (z+1) (z+2) := by
  let k:=z/8
  have a : z=8*k+3 := by unfold k;omega
  have b:=even (x:=z+1) (y:=4*k+2) (by omega)
  have c:=even (x:=4*k+2) (y:=2*k+1) (by omega)
  have d:=odd (x:=2*k+1) (y:=3*k+2) (by omega) (by omega)
  have e:=odd (x:=z+2) (y:=12*k+8) (by omega) (by omega)
  have f:=even (x:=12*k+8) (y:=6*k+4) (by omega)
  have g:=even (x:=6*k+4) (y:=3*k+2) (by omega)
  have s:=Sync.base (x:=3*k+2) rfl (by omega)
  exact ((s.left d g).left c f).left b e

theorem exits_seven (l : 27≤z) (e : z=9*u) (o : z%8=7) :
    Sync (z+1) (u-1) ∧ Sync (z+1) (3*u-1) := by
  let k:=u/8
  have a : u=8*k+7 := by unfold k;omega
  have b:=even (x:=z+1) (y:=36*k+32) (by omega)
  have c:=even (x:=36*k+32) (y:=18*k+16) (by omega)
  have d:=even (x:=18*k+16) (y:=9*k+8) (by omega)
  have f:=even (x:=u-1) (y:=4*k+3) (by omega)
  have g:=odd (x:=4*k+3) (y:=6*k+5) (by omega) (by omega)
  have i:=odd (x:=6*k+5) (y:=9*k+8) (by omega) (by omega)
  have r:=even (x:=3*u-1) (y:=12*k+10) (by omega)
  have q:=even (x:=12*k+10) (y:=6*k+5) (by omega)
  have s:=(Sync.base (x:=9*k+8) rfl (by omega)).left d i
  exact ⟨(s.left c g).left b f,(s.left c q).left b r⟩

theorem exits (l : 27≤9*u) (o : u%2=1) :
    Sync (9*u+1) (9*u+2) ∨
    (Sync (9*u+1) (3*u-1) ∧ Sync (9*u+1) (9*u-1)) ∨
    (Sync (9*u+1) (u-1) ∧ Sync (9*u+1) (3*u-1)) := by
  by_cases r : (9*u)%4=1
  · exact (exits_one l (u:=3*u) (by omega) r).imp_right Or.inl
  by_cases s : (9*u)%8=3
  · exact .inl (exits_three l s)
  exact .inr (.inr (exits_seven l rfl (by omega)))

#print axioms all_forks
#print axioms exits
end CollatzConjecture.PowerPairedClock
