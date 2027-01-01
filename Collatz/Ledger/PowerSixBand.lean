import Collatz.Ledger.PowerSixClasses
import Collatz.Ledger.PowerHitSum

/-!
# A summable set of actual sixfold comparisons

An actual minimum forces a target with no drop by the indicated
constant at any time. The finite Quick filter is weaker and admits
a proved summable majorant. No conclusion about global comparison
errors follows from summability on this restricted set alone.
-/
namespace CollatzConjecture.PowerSixBand
open PowerSixPath PowerSixTree PowerSixClasses
open PowerPairTransfer (Inv)
open PowerHitMoment (Quick)
open PowerBoundaryReciprocal (reciprocal)
open PowerHarmonic (Thin thin_iff)
open PowerBoundarySummable (label)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 65000
set_option maxHeartbeats 86000000

variable {m n u c r : ℕ} {P : ℕ → Prop}

def Pending (c u : ℕ) := ¬Quick (6*c+1) (6*u+1)

structure First (P : ℕ → Prop) (m : ℕ) : Prop where
  high : 1 < m
  missing : ¬P m
  earlier : ∀ y, 0<y → y < m → P y

structure WitnessAt (P : ℕ → Prop) (c m u : ℕ) : Prop where
  low : 0 < u
  price : u ≤ c*m
  yes : P u
  no : ¬P (6*u+1)
  pending : Pending c u
  persist : ∀ i, m ≤ shortcutStep^[i] (6*u+1)

structure ListAt (P : ℕ → Prop) (m : ℕ) : Prop extends First P m where
  cheap : ∃ u, u%2=1 ∧ WitnessAt P 8 m u
  classes : ∀ r < 3, ∃ u, u%6=2*r+1 ∧ WitnessAt P 512 m u

theorem thin (c : ℕ) : Thin (Pending c) :=
  (PowerHitSum.thin (6*c+1)).pull (f:=⟨1,6⟩) (by decide) |>.mono
    (fun i g => by change ¬Quick _ (1+6*i);rw [Nat.add_comm 1 (6*i)];exact g)

theorem summable (c : ℕ) : Summable (reciprocal (Pending c)) :=
  thin_iff.mp (thin c)

theorem first (one : P 1) (pos : 0<n) (miss : ¬P n) :
    ∃ m ≤ n, First P m := by
  classical
  have e : ∃ i, 0 < i ∧ ¬P i := ⟨n,pos,miss⟩
  obtain ⟨a,b⟩:=Nat.find_spec e
  refine ⟨Nat.find e,Nat.find_min' e ⟨pos,miss⟩,?_,b,?_⟩
  · by_contra! h
    rw [show Nat.find e=1 by omega] at b
    exact b one
  intro y p l
  by_contra d
  exact Nat.find_min e l ⟨p,d⟩

theorem First.outside (h : First P m) (inv : Inv P)
    (price : u ≤ c*m) (pos : 0<u) (yes : P u) (no : ¬P (6*u+1)) :
    WitnessAt P c m u := by
  have stay (i : ℕ) : m ≤ shortcutStep^[i] (6*u+1) := by
    by_contra! l
    exact no ((PowerWindowCenter.moved inv _ _).mpr
      (h.earlier _ (PowerHitMoment.pos (by omega) i) l))
  refine ⟨pos,price,yes,no,?_,stay⟩
  rintro ⟨j,x,e,_,g,_⟩
  have t:=stay j
  rw [e] at t
  have p:=Nat.mul_le_mul_left c t
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at g
  have:=h.high
  omega

theorem First.gather (h : First P m) (inv : Inv P) : ListAt P m := by
  have edge (q : Plan) (s : Works q) :
      ∃ v, Index q v ∧ WitnessAt P q.price m (2*v+1) := by
    by_contra e
    apply h.missing
    apply pay s inv h.high h.earlier
    intro v g a
    by_contra b
    rw [show 12*v+7=6*(2*v+1)+1 by omega] at b
    exact e ⟨v,g.1,h.outside inv g.2.1 (by omega) a b⟩
  refine ⟨h,?_,?_⟩
  · obtain ⟨v,_,u⟩:=edge _ small
    exact ⟨2*v+1,by omega,u⟩
  intro r b
  obtain ⟨v,a,u⟩:=edge _ (each r b)
  change v%3=r at a
  exact ⟨2*v+1,by omega,u⟩

def Solve (r : ℕ) :=
  ∀ u, u%6=2*r+1 → Pending 512 u → ReachesOne u → ReachesOne (6*u+1)

def SolveShort :=
  ∀ u, u%2=1 → Pending 8 u → ReachesOne u → ReachesOne (6*u+1)

theorem force (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ m, ListAt ReachesOne m := by
  obtain ⟨m,l,g,e,_⟩:=PowerSixTree.forced bad
  exact ⟨m,First.gather ⟨l,g,e⟩ invariant⟩

theorem short_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ SolveShort := by
  constructor
  · exact fun h _ _ _ _ => collatz_of_open_steps h.1 h.2 _ (by omega)
  intro h
  by_contra bad
  obtain ⟨_,a⟩:=force bad
  obtain ⟨u,b,d⟩:=a.cheap
  exact d.no (h u b d.pending d.yes)

theorem open_steps_iff (h : r < 3) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Solve r := by
  constructor
  · exact fun z _ _ _ _ => collatz_of_open_steps z.1 z.2 _ (by omega)
  intro t
  by_contra bad
  obtain ⟨_,a⟩:=force bad
  obtain ⟨u,b,d⟩:=a.classes r h
  exact d.no (t u b d.pending d.yes)

def FastLoss (r : ℕ) (reverse : Bool) (v : ℕ) :=
  Loss (trit r) (label reverse) v ∧ ¬Pending 512 (2*v+1)

theorem fast_iff (h : r < 3) (reverse : Bool) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Summable (reciprocal (FastLoss r reverse)) := by
  rw [PowerSixClasses.open_steps_iff r h reverse,←thin_iff,←thin_iff]
  constructor
  · exact fun t => t.mono (fun _ d => d.1)
  intro s
  have u : Thin (fun i => Pending 512 (2*i+1)) := by
    have q:=(thin 512).pull (f:=⟨1,2⟩) (by decide)
    exact q.mono (fun i a => by change Pending _ (1+2*i);rw [Nat.add_comm];exact a)
  apply (s.union u).mono
  intro i p
  by_cases q : Pending 512 (2*i+1)
  · exact .inr q
  exact .inl ⟨p,q⟩

#print axioms thin
#print axioms summable
#print axioms first
#print axioms First.outside
#print axioms First.gather
#print axioms force
#print axioms short_iff
#print axioms open_steps_iff
#print axioms fast_iff
end CollatzConjecture.PowerSixBand
