import Collatz.Ledger.PowerPairMultiplicity
import Collatz.Ledger.PowerThirtySecondRank

/-!
# One free omission in each group of four adjacent comparisons

Let G(n) be the label of 1+3n. Multiplication by four gives
G(4n+1) = G(n) at the level of labels. Changes inside this block
must include a paid one if the endpoints agree and at most one
change is exempt. The counting version keeps the same factor two.
-/
namespace CollatzConjecture.PowerBoundaryQuartet
open PowerPairTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 56000000
set_option maxRecDepth 45000
noncomputable section
open scoped Classical

variable {P E : ℕ → Prop} {n : ℕ}

def mark (a : Prop) : ℕ := if a then 1 else 0
def edge (a b : Prop) := mark (¬(a↔b))
def panel (a b c d : ℕ) := a+b+c+d

def line (P : ℕ → Prop) (n : ℕ) := P (1+3*n)
def changeAt (P : ℕ → Prop) (n : ℕ) := edge (line P n) (line P (n+1))
def paid (E P : ℕ → Prop) (i : ℕ) := if E i then 0 else changeAt P (i+1)
def row (f : ℕ → ℕ) (n : ℕ) := panel (f (4*n)) (f (4*n+1)) (f (4*n+2)) (f (4*n+3))
def Separated (E : ℕ → Prop) := ∀ i j, E i → E j → i<j → i+4 ≤ j
def Isolated (E : ℕ → Prop) := ∀ n, row (fun i => mark (E i)) n ≤ 1

def Test (E P : ℕ → Prop) := ∀ i, ¬E i → (P (4+3*i) ↔ P (7+3*i))

theorem halves (inv : Inv P) (x : ℕ) : P (2*x) ↔ P x := by
  have h:=inv (2*x)
  have e : Even (2*x) := ⟨x,by omega⟩
  rwa [shortcutStep,ite_eq_left e,show 2*x/2=x by omega] at h

theorem four (inv : Inv P) (n : ℕ) : line P (4*n+1) ↔ line P n := by
  unfold line
  rw [show 1+3*(4*n+1)=2*(2*(1+3*n)) by omega,halves inv,halves inv]

theorem separated (h : Separated E) : Isolated E := by
  intro n
  unfold row panel mark
  by_cases a : E (4*n)
  · have b : ¬E (4*n+1) := fun y => by have:=h _ _ a y (by omega);omega
    have c : ¬E (4*n+2) := fun y => by have:=h _ _ a y (by omega);omega
    have d : ¬E (4*n+3) := fun y => by have:=h _ _ a y (by omega);omega
    simp [a,b,c,d]
  by_cases b : E (4*n+1)
  · have c : ¬E (4*n+2) := fun y => by have:=h _ _ b y (by omega);omega
    have d : ¬E (4*n+3) := fun y => by have:=h _ _ b y (by omega);omega
    simp [a,b,c,d]
  by_cases c : E (4*n+2)
  · have d : ¬E (4*n+3) := fun y => by have:=h _ _ c y (by omega);omega
    simp [a,b,c,d]
  simp only [a,b,c,ite_false,Nat.zero_add]
  split <;> omega

theorem parity (a b c d e : Prop) :
    let k:=panel (edge a b) (edge b c) (edge c d) (edge d e)
    k ≤ edge a e ∨ 2 ≤ k := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    by_cases hd : d <;> by_cases he : e <;>
    simp [panel,edge,mark,ha,hb,hc,hd,he]

theorem charge (E P : ℕ → Prop) (i : ℕ) :
    changeAt P (i+1) ≤ paid E P i + mark (E i) := by
  by_cases h : E i
  · simp only [paid,h,ite_true,mark,Nat.zero_add,changeAt,edge]
    split <;> omega
  simp [paid,h]

theorem block (inv : Inv P) (a : Isolated E) (n : ℕ) :
    row (fun i => changeAt P (i+1)) n ≤ changeAt P n + 2*row (paid E P) n := by
  have q:=a n
  have r:=parity (line P (4*n+1)) (line P (4*n+2)) (line P (4*n+3))
    (line P (4*n+4)) (line P (4*n+5))
  have h : edge (line P (4*n+1)) (line P (4*n+5))=changeAt P n := by
    rw [show 4*n+5=4*(n+1)+1 by omega,propext (four inv n),propext (four inv (n+1))]
    rfl
  change (row (fun i => changeAt P (i+1)) n ≤ edge (line P (4*n+1)) (line P (4*n+5)) ∨
    2 ≤ row (fun i => changeAt P (i+1)) n) at r
  rw [h] at r
  have c0:=charge E P (4*n)
  have c1:=charge E P (4*n+1)
  have c2:=charge E P (4*n+2)
  have c3:=charge E P (4*n+3)
  simp only [row,panel] at q r ⊢
  omega

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem groups (f : ℕ → ℕ) (n : ℕ) :
    total f (4*n)=total (row f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,total,total,total,total,ih,total]
    unfold row panel
    omega

theorem count (inv : Inv P) (a : Isolated E) (n : ℕ) :
    total (fun i => changeAt P (i+1)) (4*n) ≤
      total (changeAt P) n + 2*total (paid E P) (4*n) := by
  rw [groups,groups (paid E P)]
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    have h:=block inv a n
    omega

theorem equal (a b : Prop) : edge a b=0 ↔ (a↔b) := by
  by_cases h : a↔b <;> simp [edge,mark,h]

theorem all_edges (inv : Inv P) (a : Isolated E) (ok : Test E P) (m : ℕ) :
    changeAt P m=0 := by
  have free (u : ℕ) : paid E P u=0 := by
    rw [paid]
    split
    · rfl
    next no =>
      apply (equal _ _).mpr
      unfold line
      rw [show 1+3*(u+1)=4+3*u by omega,show 1+3*(u+1+1)=7+3*u by omega]
      exact ok u no
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => exact (equal _ _).mpr (four inv 0).symm
    | succ u =>
      have q:=block inv a (u/4)
      rw [ih (u/4) (by omega)] at q
      simp only [row,panel,free] at q
      rcases (show u=4*(u/4) ∨ u=4*(u/4)+1 ∨ u=4*(u/4)+2 ∨ u=4*(u/4)+3 by omega) with h|h|h|h
      all_goals rw [h];omega

theorem constant (inv : Inv P) (a : Isolated E) (ok : Test E P)
    (n : ℕ) : line P n ↔ P 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ((equal _ _).mp (all_edges inv a ok n)).symm.trans ih

theorem one (inv : Inv P) (a : Isolated E) (ok : Test E P)
    (h : n%3≠0) : P n ↔ P 1 := by
  by_cases r : n%3=1
  · have t:=constant inv a ok (n/3)
    unfold line at t
    rwa [show 1+3*(n/3)=n by omega] at t
  have t:=constant inv a ok ((2*n)/3)
  unfold line at t
  rw [show 1+3*(2*n/3)=2*n by omega,halves inv] at t
  exact t

theorem open_steps_iff (a : Isolated E) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Test E ReachesOne := by
  constructor
  · intro ok i _
    have h:=collatz_of_open_steps ok.1 ok.2
    exact iff_of_true (h _ (by omega)) (h _ (by omega))
  intro ok
  apply PowerThirtySecondRank.normalized_iff.mpr
  intro j
  exact (one invariant a ok (n:=899+2187*j) (by omega)).trans
    (one invariant a ok (n:=8084+19683*j) (by omega)).symm

#print axioms halves
#print axioms four
#print axioms separated
#print axioms parity
#print axioms charge
#print axioms block
#print axioms groups
#print axioms count
#print axioms equal
#print axioms all_edges
#print axioms constant
#print axioms one
#print axioms open_steps_iff
end
end CollatzConjecture.PowerBoundaryQuartet
