import Collatz.Community.Ledger.Row314RelayBounded
import Collatz.Community.Ledger.Row314RelayShell

/-!
One multiplicative interval of physical buyers certifies all smaller
unit labels. Arbitrarily far apart intervals suffice on a common rank.
-/
namespace CollatzConjecture.Row314RelayIslands
open Row314CriticalTransfer (Inv Valid Active)
open Row314RelayLimit (Cover Need Remaining)
open Row314RelayBounded (Serves Pack Holds Adj)
open Row314RelayTicket (Clean)
open Row314RelayShell (Band)
open Row314RelayAway (Single)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
set_option maxRecDepth 34000
set_option maxHeartbeats 17000000

variable {S P D : ℕ → Prop} {k n d x : ℕ}

def Scale (S : ℕ → Prop) (k : ℕ) :=
  0< k ∧ ∀ t, ∃ xs, Pack S t k xs ∧ ∀ P : ℕ → Prop, Inv P → Holds xs P → Adj t P

def Block (S : ℕ → Prop) (k n d : ℕ) := S d ∧ n≤ d ∧ d≤6*k*k*n
def Paid (S : ℕ → Prop) (k n : ℕ) (P : ℕ → Prop) :=
  ∀ d, Block S k n d → Q P d
def Unbounded (D : ℕ → Prop) := ∀ N, ∃ n, N≤ n ∧ D n
def Selected (S : ℕ → Prop) (k : ℕ) (D : ℕ → Prop) (d : ℕ) :=
  ∃ n, D n ∧ Block S k n d

theorem scale (a : Serves S Adj) : ∃ k, Scale S k := by
  obtain ⟨k,p⟩:=a
  refine ⟨k+1,Nat.succ_pos _,fun t => ?_⟩
  obtain ⟨xs,g,r⟩:=p t
  exact ⟨xs,g.up (Nat.le_succ k),r⟩

theorem band (i : Inv P) (a : Scale S k) (h : Paid S k n P) : Band P (k*n) := by
  intro t l u
  obtain ⟨xs,g,r⟩:=a.2 t
  apply r P i
  intro d e
  obtain ⟨s,v,w⟩:=g.2 d e
  refine h d ⟨s,Nat.le_of_mul_le_mul_left (l.trans v) a.1,?_⟩
  calc
    _ ≤ k*(6*(k*n)) := w.trans (Nat.mul_le_mul_left _ u)
    _ = _ := by ring

theorem low (i : Inv P) (a : Scale S k) (p : 0< n) (h : Paid S k n P)
    (u : x%3≠0) (w : x≤6*k*n) : P x ↔ P 1 :=
  Row314RelayShell.constant_below (Nat.mul_pos a.1 p) i (band i a h) u
    (by rwa [←Nat.mul_assoc])

theorem missed (i : Inv P) (a : Scale S k) (u : x%3≠0) (e : ¬(P x ↔ P 1))
    (l : x≤ n) : ∃ d, Block S k n d ∧ ¬Q P d := by
  have w : x≤6*k*n := l.trans (Nat.le_mul_of_pos_left _ (by have:=a.1;omega))
  by_contra no
  exact e (low i a (by omega) (fun b h => Classical.byContradiction fun z => no ⟨b,h,z⟩) u w)

theorem enough (i : Inv P) (a : Scale S k)
    (h : ∀ N, ∃ n, N≤ n ∧ Paid S k n P) (x : ℕ) (p : 0< x) : P x ↔ P 1 := by
  apply Row314RelayShell.complete i _ x p
  intro N
  obtain ⟨n,l,w⟩:=h N
  exact ⟨k*n,l.trans (Nat.le_mul_of_pos_left _ a.1),band i a w⟩

theorem criterion (a : Scale S k) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ N, ∃ n, N≤ n ∧ Paid S k n ReachesOne := by
  constructor
  · intro done N
    have c:=collatz_of_open_steps done.1 done.2
    refine ⟨N+1,by omega,fun d h => ?_⟩
    have p:=h.2.1
    exact iff_of_true (c d (by omega)) (c (9*d-1) (by omega))
  intro h
  exact open_steps_of_collatz fun x p =>
    (enough reachesOne_shortcut_invariant a h x p).mpr ⟨0,rfl⟩

theorem cover (c : ∀ d, S d → Clean d) (a : Scale S k) (h : Unbounded D) :
    Cover (Selected S k D) where
  sound d g := by
    obtain ⟨_,_,e⟩:=g
    exact c d e.1
  total := by
    intro b v P i pay
    have t : ∀ N, ∃ n, N≤ n ∧ Paid S k n P := by
      intro N
      obtain ⟨n,l,z⟩:=h N
      exact ⟨n,l,fun d m => pay _ ⟨n,z,m⟩⟩
    exact (enough i a t b v.1).trans
      (enough i a t (9*b-1) (by have:=v.1;omega)).symm

theorem restrict (c : ∀ d, S d → Clean d) (a : Serves S Adj) :
    ∃ k, Scale S k ∧ ∀ D : ℕ → Prop, Unbounded D → Cover (Selected S k D) := by
  obtain ⟨k,b⟩:=scale a
  exact ⟨k,b,fun _ h => cover c b h⟩

theorem single :
    ∃ k, Scale Single k ∧ ∀ D : ℕ → Prop, Unbounded D → Cover (Selected Single k D) :=
  restrict (fun _ h => Row314RelayAway.narrow h) Row314RelayBounded.single_adj

theorem paid (c : ∀ d, S d → Clean d) (a : Scale S k) (h : Unbounded D)
    (i : Inv P) (v : Valid d) (m : ¬Selected S k D d)
    (b : Row314CommonRank.Below (Row314RelayLimit.rank (Selected S k D)) P d) : Q P d :=
  Row314RelayLimit.paid (cover c a h) i v m b

theorem open_steps_iff (c : ∀ d, S d → Clean d) (a : Scale S k) (h : Unbounded D) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining (Selected S k D) ReachesOne :=
  Row314RelayLimit.open_steps_iff (cover c a h)

#print axioms scale
#print axioms band
#print axioms low
#print axioms missed
#print axioms enough
#print axioms criterion
#print axioms cover
#print axioms restrict
#print axioms single
#print axioms paid
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayIslands
