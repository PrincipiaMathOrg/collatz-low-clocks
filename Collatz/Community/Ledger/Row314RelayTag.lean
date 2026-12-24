import Collatz.Community.Ledger.Row314RelayArrows
import Collatz.Community.Ledger.Row314RelayTen

/-!
A fixed direction on each odd unit column. A count of the exponent
does not change the direction. At the physical caller the only
available earlier requests are the smaller directed vertical steps.
-/
namespace CollatzConjecture.Row314RelayTag
open Row314CriticalTransfer (Inv Valid)
open Row314RelayArrows (Plan Arrow All Prior Active Below Cover)
open Row314RelayLattice (F)
open Row314RelayTen (D)
open Row314RelayInterval (contact)
open ThreeLowPairRank (Q)
set_option maxRecDepth 35000
set_option maxHeartbeats 8700000

abbrev Sites := ℕ → ℕ → Prop

def UnitBase (x : ℕ) := x%2=1 ∧ x%3≠0
def Ask (R : Sites) (d : ℕ → Bool) (b : ℕ) (s : Bool) :=
  ∃ x j : ℕ, UnitBase x ∧ R x j ∧ b=D (9^j*x) ∧ s=d x
def One (P : ℕ → Prop) (s : Bool) (u : ℕ) :=
  if s then F P (9*u) → F P u else F P u → F P (9*u)
def Law (R : Sites) (d : ℕ → Bool) (P : ℕ → Prop) :=
  ∀ x j, UnitBase x → R x j → One P (d x) (9^j*x)
def Adequate (R : Sites) (d : ℕ → Bool) :=
  ∀ P : ℕ → Prop, Inv P → Law R d P → ∀ b, Valid b → Q P b
def Before (R : Sites) (d : ℕ → Bool) (P : ℕ → Prop) (u : ℕ) :=
  ∀ y k, UnitBase y → R y k → 9^k*y< u → One P (d y) (9^k*y)

variable {P : ℕ → Prop} {d : ℕ → Bool} {R : Sites} {x y j k b u : ℕ} {s t : Bool}

theorem base (p : UnitBase x) (q : UnitBase y) (h : 9^j*x=9^k*y) : x=y := by
  have f:=p.2
  have g:=q.2
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simpa using h
    | succ k =>
      rw [pow_zero,one_mul,pow_succ',Nat.mul_assoc] at h
      omega
  | succ j ih =>
    cases k with
    | zero =>
      rw [pow_zero,one_mul,pow_succ',Nat.mul_assoc] at h
      omega
    | succ k =>
      rw [pow_succ',pow_succ' (9:ℕ) k,Nat.mul_assoc 9,Nat.mul_assoc 9] at h
      exact ih (k:=k) (by omega)

theorem unique (a : Ask R d b s) (z : Ask R d b t) : s=t := by
  obtain ⟨x,j,p,_,h,rfl⟩:=a
  obtain ⟨y,k,q,_,e,rfl⟩:=z
  have w:=h.symm.trans e
  unfold D at w
  rw [base (j:=j) (k:=k) p q (by omega)]

theorem physical (i : Inv P) (s : Bool) (u : ℕ) : Arrow P (D u) s ↔ One P s u := by
  have l : P (10+18874368*u) ↔ P (1+177147*u) :=
    contact (x:=⟨10,18874368⟩) (y:=⟨1,177147⟩) (i:=21) (j:=0) i (by decide +kernel) u
  have h : P (89+169869312*u) ↔ P (1+1594323*u) :=
    contact (x:=⟨89,169869312⟩) (y:=⟨1,1594323⟩) (i:=21) (j:=0) i (by decide +kernel) u
  cases s <;>
    simp only [Arrow,Row314RelayArrows.left,Row314RelayArrows.right,One,Bool.false_eq_true,
      if_true,if_false,D,F,show 9*(10+18874368*u)-1=89+169869312*u by omega,
      show 177147*(9*u)=1594323*u by omega,l,h]

theorem law (i : Inv P) : All (Ask R d) P ↔ Law R d P := by
  constructor
  · intro a x j p h
    exact (physical i _ _).mp (a _ _ ⟨x,j,p,h,rfl,rfl⟩)
  rintro a b s ⟨x,j,p,h,rfl,rfl⟩
  exact (physical i _ _).mpr (a _ _ p h)

theorem cover (h : Adequate R d) : Cover (Ask R d) where
  valid := by
    rintro b s ⟨x,j,_,_,rfl,_⟩
    unfold D
    constructor <;> omega
  unique := fun _ _ _ a t => unique a t
  total := fun P i a => h P i ((law i).mp a)

theorem prior (i : Inv P) : Prior (Ask R d) P (D u) ↔ Before R d P u := by
  constructor
  · intro a y k p g l
    apply (physical i _ _).mp
    exact a _ _ ⟨y,k,p,g,rfl,rfl⟩ (by unfold D;omega)
  rintro a b s ⟨y,k,p,g,rfl,rfl⟩ l
  exact (physical i _ _).mpr (a _ _ p g (by unfold D at l;omega))

theorem budget (h : Adequate R d) (i : Inv P) (p : UnitBase x) (g : R x j) :
    Below (Ask R d) P (D (9^j*x)) (d x) ↔ Before R d P (9^j*x) :=
  (Row314RelayArrows.budget (cover h) i ⟨x,j,p,g,rfl,rfl⟩).trans (prior i)

def Remaining (R : Sites) (d : ℕ → Bool) (P : ℕ → Prop) :=
  ∀ x j, UnitBase x → R x j → Active (Ask R d) (D (9^j*x)) (d x) →
    Before R d P (9^j*x) → One P (d x) (9^j*x)

theorem open_steps_iff (h : Adequate R d) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining R d ReachesOne := by
  rw [Row314RelayArrows.open_steps_iff (cover h)]
  have i:=OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  constructor
  · intro a x j _ _ q w
    exact (physical i _ _).mp (a _ _ q ((prior i).mpr w))
  intro a b s q w
  obtain ⟨x,j,p,g,rfl,rfl⟩:=Row314RelayArrows.selected (cover h) q
  exact (physical i _ _).mpr (a x j p g q ((prior i).mp w))

#print axioms base
#print axioms unique
#print axioms physical
#print axioms law
#print axioms cover
#print axioms prior
#print axioms budget
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayTag
