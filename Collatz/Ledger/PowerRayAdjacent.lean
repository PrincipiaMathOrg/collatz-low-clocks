import Collatz.Ledger.PowerRayEscape

/-!
# The exact adjacent progression for an arbitrary common depth

The two-tower period at s is equivalent to adjacent agreement
on the positive multiples of 3^s. At the last possible failure,
only a coefficient prime to three with at most one factor two
can remain. Both directions hold for every invariant predicate.
-/
namespace CollatzConjecture.PowerRayAdjacent
open PowerPairTransfer (Inv)
open PowerRayUniversal (Pair Period Every)
open PowerRayUnit (home unit unitThree threes)
open PowerRayTernary (multiply oddStep)
open PowerBoundaryQuartet (halves)
open PowerRayLift (F)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 82000
set_option maxHeartbeats 10500000

variable {P : ℕ → Prop} {s t n m i j x : ℕ}

def Link (P : ℕ → Prop) (s n : ℕ) :=
  P (3^s*n) ↔ P (1+3^s*n)

def Row (P : ℕ → Prop) (s : ℕ) :=
  ∀ n, 0 < n → Link P s n

def Band (P : ℕ → Prop) (s : ℕ) :=
  ∀ n, n%4≠0 → Link P s n

def Rim (P : ℕ → Prop) (s : ℕ) :=
  ∀ n, n%3≠0 → n%4≠0 → Link P s n

theorem high (inv : Inv P) (h : Period P s) (p : 0 < n) (l : s ≤ j+1) :
    P (3^j*n) ↔ home P s n := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    by_cases u : n%3=0
    · have t:=ih (n/3) (by omega) (j:=j+1) (by omega) (by omega)
      rw [show 3^(j+1)*(n/3)=3^j*n by
        rw [pow_succ,Nat.mul_assoc,show 3*(n/3)=n by omega]] at t
      have e:=unitThree inv h (n/3)
      rw [show 3*(n/3)=n by omega] at e
      exact t.trans e.symm
    exact (multiply inv h l u).trans (unit inv h u)

theorem row (inv : Inv P) (h : Period P s) : Row P s := by
  intro n p
  exact high inv h p (j:=s) (by omega)

theorem up (inv : Inv P) (h : Band P s) (n : ℕ) :
    P (3^s*(3*n)) ↔ P (3^s*n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · simp [z]
    by_cases o : n%2=1
    · have g:=oddStep inv (PowerRayUnit.odd n s o)
      rw [show 3*(3^s*n)=3^s*(3*n) by ring] at g
      exact (h (3*n) (by omega)).trans g.symm
    have e:=ih (n/2) (by omega)
    have eq : P (3^s*(3*(2*(n/2)))) ↔ P (3^s*(2*(n/2))) := by
      rw [show 3^s*(3*(2*(n/2)))=2*(3^s*(3*(n/2))) by ring,
          show 3^s*(2*(n/2))=2*(3^s*(n/2)) by ring]
      exact (halves inv _).trans (e.trans (halves inv _).symm)
    rwa [show 2*(n/2)=n by omega] at eq

theorem extend (inv : Inv P) (h : Band P s) : Row P s := by
  intro n p
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n%4=0
    · have r:=ih (3*(n/4)) (by omega) (by omega)
      have a:=up inv h (n/4)
      have b:=PowerRayUniversal.two inv (3^s*(n/4))
      rw [show 3*(3^s*(n/4))=3^s*(3*(n/4)) by ring,
          show 4*(3^s*(n/4))=3^s*n by
            rw [show 4*(3^s*(n/4))=3^s*(4*(n/4)) by ring,
              show 4*(n/4)=n by omega]] at b
      have c : P (3^s*n) ↔ P (3^s*(n/4)) := by
        have e:=PowerRayUnit.powers inv 2 (3^s*(n/4))
        rwa [show 2^2*(3^s*(n/4))=3^s*n by
          rw [show 2^2*(3^s*(n/4))=3^s*(4*(n/4)) by ring,
            show 4*(n/4)=n by omega]] at e
      exact c.trans (a.symm.trans (r.trans b.symm))
    exact h n z

theorem row_iff (inv : Inv P) (s : ℕ) : Period P s ↔ Row P s := by
  refine ⟨row inv,?_⟩
  intro r n
  by_cases z : n=0
  · simp [Pair,z]
  have g : Band P s := fun n p=>r n (by omega)
  have t : ∀ k, P (3^s*(3^k*n)) ↔ P (3^s*n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 3^(k+1)*n=3*(3^k*n) by ring]
      exact (up inv g _).trans ih
  unfold Pair
  rw [show 3^(s+4)*n=3^s*(3^4*n) by ring]
  exact (r _ (by positivity)).symm.trans ((t 4).trans (r n (by omega)))

theorem band_iff (inv : Inv P) (s : ℕ) : Period P s ↔ Band P s :=
  (row_iff inv s).trans ⟨fun g n p=>g n (by omega), extend inv⟩

theorem lower_iff (inv : Inv P) (h : Period P (s+1)) : Period P s ↔ Rim P s := by
  rw [band_iff inv]
  refine ⟨fun b n _ q=>b n q,?_⟩
  intro g n q
  by_cases u : n%3=0
  · have a:=row inv h (n/3) (by omega)
    unfold Link at a
    rw [pow_succ,Nat.mul_assoc,show 3*(n/3)=n by omega] at a
    exact a
  exact g n u q

def Lower (P : ℕ → Prop) :=
  ∀ s, 2 ≤ s → Period P (s+1) → Rim P s

theorem descend (inv : Inv P) (g : Lower P) (h : Period P s) : Period P 2 := by
  induction s with
  | zero => exact PowerRayUniversal.later h (by decide)
  | succ s ih =>
    by_cases l : 2 ≤ s
    · exact ih ((lower_iff inv h).mpr (g s l h))
    exact PowerRayUniversal.later h (by omega)

theorem all_levels_iff : Every ↔ Lower ReachesOne := by
  rw [PowerRayUniversal.all_levels_iff]
  constructor
  · intro g s _ h n _ a
    obtain ⟨c,d⟩:=g ⟨s+1,h⟩
    have p : 0 < n:= by omega
    exact iff_of_true (collatz_of_open_steps c d _ (by positivity))
      (collatz_of_open_steps c d _ (by positivity))
  rintro g ⟨s,h⟩
  exact PowerRayTernary.shallow (descend invariant g h) le_rfl

#print axioms high
#print axioms row
#print axioms up
#print axioms extend
#print axioms row_iff
#print axioms band_iff
#print axioms lower_iff
#print axioms descend
#print axioms all_levels_iff
end CollatzConjecture.PowerRayAdjacent
