import Collatz.Ledger.PowerRayUnit
import Collatz.Ledger.EvenTriplingReduction

/-!
# The remaining low powers in the universal implication

One common period on the positive tower is equivalent to recovering
all ternary units, with the same threshold. At odd units, applying
one odd step gives every large multiplicative power of three. It
remains to exclude a return from the first tripling failure.
-/
namespace CollatzConjecture.PowerRayTernary
open PowerPairTransfer (Inv)
open PowerRayUniversal (Pair Period Every)
open PowerRayUnit (unit threes home powers)
open PowerRayLift (F)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000

variable {P : ℕ → Prop} {x y r j k s d n a b : ℕ}

def Recovery (P : ℕ → Prop) (s : ℕ) :=
    ∀ j, s ≤ j → ∀ x, x%3≠0 → (P (1+3^j*x) ↔ P x)

theorem recover (inv : Inv P) (h : Period P s) : Recovery P s :=
  fun _ l x u => (threes inv h l x).trans (unit inv h u).symm

theorem recover_iff (inv : Inv P) (s : ℕ) : Period P s ↔ Recovery P s := by
  refine ⟨recover inv,?_⟩
  intro h x
  suffices g : ∀ t, s ≤ t → Pair P t x from g s le_rfl
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro t l
    by_cases z : x=0
    · simp [Pair,z]
    by_cases u : x%3=0
    · rw [show x=3^1*(x/3) by omega, PowerRayUniversal.multiply]
      exact ih (x/3) (by omega) (t+1) (by omega)
    exact (h (t+4) (by omega) x u).trans (h t l x u).symm

theorem oddStep (inv : Inv P) (o : x%2=1) : P x ↔ P (1+3*x) := by
  have e:=turn inv (x:=x) (y:=(1+3*x)/2) o (by omega)
  have g:=e.trans (halves inv _).symm
  rwa [show 2*((1+3*x)/2)=1+3*x by omega] at g

theorem multiply (inv : Inv P) (h : Period P s) (y : s ≤ k+1) (u : x%3≠0) :
    P (3^k*x) ↔ P x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases o : x%2=1
    · have t:=oddStep inv (PowerRayUnit.odd x k o)
      rw [show 3*(3^k*x)=3^(k+1)*x by ring] at t
      exact t.trans (recover inv h _ y x u)
    have l:=ih (x/2) (by omega) (by omega)
    have a : P (3^k*(2*(x/2))) ↔ P (2*(x/2)) := by
      rw [show 3^k*(2*(x/2))=2*(3^k*(x/2)) by ring]
      exact (halves inv _).trans (l.trans (halves inv _).symm)
    rwa [show 2*(x/2)=x by omega] at a

theorem shallow (h : Period ReachesOne s) (l : s ≤ 2) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply open_steps_of_collatz
  apply collatz_of_unitOneTripling_oneOddStep
  intro q u
  exact (multiply invariant h (k:=1) l (x:=q) (by omega)).symm

def Return (P : ℕ → Prop) (s x k : ℕ) :=
  x%12=1 ∧ 2 ≤ k ∧ k+1 ≤ s ∧ (P (3^k*x) ↔ P x) ∧
    ∀ i, 1 ≤ i → i < k → ¬ (P (3^i*x) ↔ P x)

theorem firstReturn (inv : Inv P) (h : Period P s) (u : x%12=1)
    (no : ¬ (P x ↔ P (3*x))) : ∃ k, Return P s x k := by
  classical
  have s3 : 3 ≤ s := by
    by_contra! bad
    exact no (multiply inv h (k:=1) (by omega) (x:=x) (by omega)).symm
  have e : ∃ k, 1 ≤ k ∧ (P (3^k*x) ↔ P x) :=
    ⟨s-1, by omega, multiply inv h (by omega) (by omega)⟩
  let k:=Nat.find e
  have p : 1 ≤ k ∧ (P (3^k*x) ↔ P x) := Nat.find_spec e
  have l : k ≤ s-1 := Nat.find_min' e ⟨by omega,multiply inv h (by omega) (by omega)⟩
  have z : k≠1 := by
    intro t
    rw [t] at p
    exact no p.2.symm
  exact ⟨k,u,by omega,by omega,p.2,fun _ a b c => Nat.find_min e b ⟨a,c⟩⟩

theorem low_iff (h : Period ReachesOne s) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ¬ ∃ x k, Return ReachesOne s x k := by
  constructor
  · rintro ⟨g,b⟩ ⟨x,k,u,v,_,_,n⟩
    exact n 1 le_rfl v (iff_of_true (collatz_of_open_steps g b _ (by norm_num;omega))
      (collatz_of_open_steps g b x (by omega)))
  intro all
  apply open_steps_of_collatz
  apply collatz_of_unitOneTripling_oneOddStep
  intro x u
  by_contra n
  exact all ⟨x,firstReturn invariant h u n⟩

theorem obstruction : Every ↔
    ¬ ∃ s x k, Recovery ReachesOne s ∧ Return ReachesOne s x k := by
  rw [PowerRayUniversal.all_levels_iff]
  constructor
  · rintro m ⟨s,x,k,b,t⟩
    have h:=(recover_iff invariant s).mpr b
    exact (low_iff h).mp (m ⟨s,h⟩) ⟨x,k,t⟩
  rintro g ⟨s,h⟩
  apply (low_iff h).mpr
  rintro ⟨x,k,t⟩
  exact g ⟨s,x,k,recover invariant h,t⟩

#print axioms recover
#print axioms recover_iff
#print axioms oddStep
#print axioms multiply
#print axioms shallow
#print axioms firstReturn
#print axioms low_iff
#print axioms obstruction
end CollatzConjecture.PowerRayTernary
