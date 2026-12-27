import Collatz.Ledger.PowerSixTriple

/-!
# The bought interval and the one possible residue above it

Earlier odd comparisons pay all of 1 modulo 3 below the next target.
For 2 modulo 3, take one or two smaller odd predecessors. The only
uncovered units below the target are 23 modulo 36 in its upper quarter.
-/
namespace CollatzConjecture.PowerSixFunds
open PowerPairTransfer (Inv)
open PowerSixShort (turn)
open PowerSixOrder (Below)
open PowerSixTriple (interval source previous)
open PowerBoundaryQuartet (halves)
open PowerWindowCenter (moved)
open PowerHitMoment (Quick)
set_option maxRecDepth 65000
set_option maxHeartbeats 84000000

variable {P : ℕ → Prop} {x u : ℕ}

def Bought (u x : ℕ) :=
  0 < x ∧ (x < 3*u ∨ (x < 6*u+1 ∧ x%3≠0 ∧ (x%36≠23 ∨ 2*x < 9*u+1)))

theorem quarter (inv : Inv P) (r : x%4=1) : P x ↔ P ((3*x+1)/4) := by
  have a:=turn inv (x:=x) (y:=2*((3*x+1)/4)) (by omega) (by omega)
  exact a.trans (halves inv _)

theorem back (inv : Inv P) (r : x%3=2) : P x ↔ P ((2*x-1)/3) :=
  (turn inv (by omega) (by omega)).symm

theorem even (inv : Inv P) (one : P 1) (l : Below P u)
    (a : 0 < x) (r : x%3≠0) (p : x%2=0) (t : x < 6*u+1) : P x := by
  have s : x < 6*u := by omega
  rw [show x=2*(x/2) by omega]
  exact (halves inv _).mpr (interval inv one l (by omega) (by omega))

theorem ones (inv : Inv P) (one : P 1) (l : Below P u)
    (r : x%3=1) (t : x < 6*u+1) : P x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases a : x=1
    · rwa [a]
    by_cases e : x%2=0
    · exact even inv one l (by omega) (by omega) e t
    by_cases q : x%4=1
    · apply (quarter inv q).mpr
      exact ih _ (by omega) (by omega) (by omega)
    exact previous inv one l (by omega) t

theorem unit (inv : Inv P) (one : P 1) (l : Below P u)
    (r : x%3≠0) (t : x < 6*u+1) (q : x%36≠23 ∨ 2*x < 9*u+1) : P x := by
  by_cases a : x%3=1
  · exact ones inv one l a t
  have g : x%3=2 := by omega
  by_cases e : x%2=0
  · exact even inv one l (by omega) r e t
  by_cases v : x%4=1
  · apply (quarter inv v).mpr
    apply ones inv one l <;> omega
  have o : x%4=3 := by omega
  apply (back inv g).mpr
  by_cases b : (2*x-1)/3 < 3*u
  · exact interval inv one l (by omega) b
  have m : (2*x-1)/3%3≠0 := by
    intro f
    have y : x%9=5 := by omega
    have z : x%36=23 := by omega
    omega
  by_cases j : (2*x-1)/3%3=1
  · exact ones inv one l j (by omega)
  apply (back inv (by omega)).mpr
  exact interval inv one l (by omega) (by omega)

theorem buy (inv : Inv P) (one : P 1) (l : Below P u)
    (q : Bought u x) : P x := by
  rcases q with ⟨p,s|⟨t,r,c⟩⟩
  · exact interval inv one l p s
  exact unit inv one l r t c

theorem step (r : x%3≠0) : shortcutStep x%3≠0 := by
  rw [shortcutStep]
  split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

theorem forever (r : x%3≠0) (i : ℕ) : shortcutStep^[i] x%3≠0 := by
  induction i with
  | zero => exact r
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact step ih

theorem floor (inv : Inv P) (one : P 1) (l : Below P u)
    (no : ¬P (6*u+1)) (i : ℕ) :
    let z:=shortcutStep^[i] (6*u+1)
    6*u+1 ≤ z ∨ (z%36=23 ∧ 9*u+1≤2*z) := by
  dsimp only
  have r:=forever (x:=6*u+1) (by omega) i
  by_contra! a
  exact no ((moved inv _ i).mpr (unit inv one l r a.1 (by tauto)))

theorem slow (inv : Inv P) (one : P 1) (l : Below P u) (o : u%2=1)
    (no : ¬P (6*u+1)) : ¬Quick 2 (6*u+1) := by
  rintro ⟨i,z,a,_,p,_⟩
  have v:=floor inv one l no i
  dsimp only at v
  rw [a] at v
  omega

theorem three_eight (inv : Inv P) (one : P 1) (l : Below P u)
    (s : u%8=3) : P (6*u+1) := by
  obtain ⟨t,rfl⟩ : ∃ t, u=8*t+3 := ⟨u/8,by omega⟩
  have a:=turn inv (x:=6*(8*t+3)+1) (y:=72*t+29) (by omega) (by omega)
  have b:=turn inv (x:=72*t+29) (y:=2*(2*(27*t+11))) (by omega) (by omega)
  have c:=turn inv (x:=18*t+7) (y:=27*t+11) (by omega) (by omega)
  exact a.mpr (b.mpr ((halves inv _).mpr ((halves inv _).mpr
    (c.mp (interval inv one l (by omega) (by omega))))))

#print axioms quarter
#print axioms back
#print axioms even
#print axioms ones
#print axioms unit
#print axioms buy
#print axioms step
#print axioms forever
#print axioms floor
#print axioms slow
#print axioms three_eight
end CollatzConjecture.PowerSixFunds
