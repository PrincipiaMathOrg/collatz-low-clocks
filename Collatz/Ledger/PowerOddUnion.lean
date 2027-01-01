import Collatz.Ledger.PowerOddPrune
import Collatz.Ledger.PowerOddTargets

/-!
# Finite contractions of normalized links

Process the live parameters in order. At every link keep the
smaller current representative of its two endpoints. No old merge
can be lost. For each pair of odd indices this test eventually
identifies the pair exactly when no invariant distinguishes it.
-/
namespace CollatzConjecture.PowerOddUnion
open PowerPairTransfer (Inv)
open PowerSixRedirect (Route route)
open PowerOddExit (Same)
open PowerOddNormal (normal)
open PowerOddPrune (left right left_odd right_odd Live)
open PowerOddFold (one_stop)
open PowerOddTargets (Includes)
set_option maxRecDepth 108000
set_option maxHeartbeats 153000000

variable {R : Route} {x y z a b n k j : ℕ}

def glue (a b x : ℕ) := if x=a ∨ x=b then min a b else x

theorem fixed (u : R.Fixed a) (v : R.Fixed b) (o : R.Fixed x) :
    R.Fixed (glue a b x) := by
  unfold glue
  split
  · rcases le_total a b with h|h
    · rwa [min_eq_left h]
    rwa [min_eq_right h]
  exact o

theorem down (a b x : ℕ) : glue a b x ≤ x := by unfold glue;split <;> omega

theorem twice (a b x : ℕ) : glue a b (glue a b x)=glue a b x := by
  unfold glue
  split_ifs <;> omega

theorem label (h : Same a b) (x : ℕ) : Same (glue a b x) x := by
  intro P inv
  have e:=h P inv
  unfold glue
  split
  · rename_i w
    rcases le_total a b with t|t
    · rw [min_eq_left t]
      rcases w with rfl|rfl
      · rfl
      exact e
    rw [min_eq_right t]
    rcases w with rfl|rfl
    · exact e.symm
    rfl
  rfl

def weld (R : Route) (u : R.Fixed a) (v : R.Fixed b) (h : Same a b) : Route where
  dest x := glue a b (R.dest x)
  odd o := (fixed u v (R.fixed o)).1
  down o := (down _ _ _).trans (R.down o)
  stable o := by rw [(fixed u v (R.fixed o)).2,twice]
  same inv o := (label h _ _ inv).trans (R.same inv o)

theorem across (R : Route) (n : ℕ) : Same (R.dest (left n)) (R.dest (right n)) := by
  intro P inv
  exact (R.same inv (left_odd n)).trans ((PowerOddFold.same n P inv).trans
    (R.same inv (right_odd n)).symm)

def add (R : Route) (n : ℕ) :=
  if Live n then weld R (R.fixed (left_odd n)) (R.fixed (right_odd n)) (across R n)
  else R

theorem add_contact (R : Route) (l : Live n) :
    (add R n).dest (left n)=(add R n).dest (right n) := by
  rw [add,ite_eq_left l]
  simp only [weld,glue,true_or,or_true,ite_true]

theorem through (R : Route) (n : ℕ) (o : x%2=1) :
    (add R n).dest (R.dest x)=(add R n).dest x := by
  unfold add
  split
  · simp only [weld,R.stable o]
  exact R.stable o

def stage (R : Route) : ℕ → Route
 | 0 => R
 | n+1 => add (stage R n) n

theorem retain (R : Route) (o : x%2=1) (l : k≤j) :
    (stage R j).dest ((stage R k).dest x)=(stage R j).dest x := by
  induction j with
  | zero =>
    rw [show k=0 by omega]
    exact (stage R 0).stable o
  | succ j ih =>
    rcases l.eq_or_lt with e|e
    · rw [e]
      exact (stage R _).stable o
    rw [stage,←through (stage R j) j ((stage R k).odd o),ih (by omega),through _ _ o]

theorem monotone (R : Route) (o : x%2=1) (l : k≤j) :
    (stage R j).dest x ≤ (stage R k).dest x := by
  have a:=(stage R j).down ((stage R k).odd o)
  rwa [retain R o l] at a

theorem old (f : (stage R j).Fixed x) (l : k≤j) : (stage R k).Fixed x := by
  have a:=monotone R f.1 l
  rw [f.2] at a
  exact ⟨f.1,le_antisymm ((stage R k).down f.1) a⟩

theorem retains (R : Route) (k : ℕ) (o : x%2=1) :
    (stage R k).dest (R.dest x)=(stage R k).dest x :=
  retain R o (Nat.zero_le k)

theorem includes (h : Includes R) (k : ℕ) : Includes (stage R k) := by
  intro x o
  rw [←retains R k (route.odd o),h o,retains R k o]

theorem persists (a : x%2=1) (b : y%2=1)
    (e : (stage R k).dest x=(stage R k).dest y) (l : k≤j) :
    (stage R j).dest x=(stage R j).dest y := by
  rw [←retain R a l,e,retain R b l]

theorem contact (R : Route) (h : n<k) :
    (stage R k).dest (left n)=(stage R k).dest (right n) := by
  have hit : ∀ i, Live i → i<k →
      (stage R k).dest (left i)=(stage R k).dest (right i) := by
    intro i l w
    exact persists (k:=i+1) (left_odd i) (right_odd i)
      (by rw [stage];exact add_contact _ l) w
  by_cases a : n%6=0
  · rw [show n=6*(n/6) by omega,PowerOddPrune.loop]
  by_cases b : n%6=4
  · rw [show n=6*(n/6)+4 by omega,PowerOddPrune.repeat_left,PowerOddPrune.repeat_right]
    exact hit _ (by unfold Live;omega) (by omega)
  exact hit n ⟨a,b⟩ h

def Meet (R : Route) (x y : ℕ) :=
  ∃ k, (stage R k).dest x=(stage R k).dest y

theorem closed (R : Route) (o : x%2=1) : PowerOddFold.Links (Meet R x) := by
  intro n
  change Meet R x (left n) ↔ Meet R x (right n)
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k+n+1,(persists o (left_odd n) e (by omega)).trans (contact R (by omega))⟩
  rintro ⟨k,e⟩
  exact ⟨k+n+1,(persists o (right_odd n) e (by omega)).trans (contact R (by omega)).symm⟩

theorem finite_iff (R : Route) (o : x%2=1) (p : y%2=1) :
    Meet R x y ↔ Same x y := by
  constructor
  · rintro ⟨k,e⟩ P i
    have a:= (stage R k).same i o
    rw [e] at a
    exact a.symm.trans ((stage R k).same i p)
  intro q
  have h:=q _ (PowerOddFold.exact_iff.mp (closed R o))
  rw [PowerOddNormal.fixed o,PowerOddNormal.fixed p] at h
  exact h.mp ⟨0,rfl⟩

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem at_one (R : Route) (o : x%2=1) :
    ReachesOne (6*x+1) ↔ ∃ k, (stage R k).dest x=1 := by
  have q:=finite_iff R o (y:=1) rfl
  constructor
  · intro h
    have a : Same x 1 := fun _ i => (PowerFirstCover.at_one i h).trans
      (PowerFirstCover.at_one i PowerOddNormal.seven).symm
    obtain ⟨k,e⟩:=q.mpr a
    exact ⟨k,e.trans (one_stop _)⟩
  rintro ⟨k,e⟩
  exact (q.mp ⟨k,e.trans (one_stop _).symm⟩ _ invariant).mpr PowerOddNormal.seven

def Descent (R : Route) := ∀ x, R.Fixed x → 1<x → ∃ k, (stage R k).dest x<x

theorem descends (h : Descent R) (o : x%2=1) : ReachesOne (6*x+1) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases e : x=1
    · subst x;exact PowerOddNormal.seven
    have a : ∃ k, (stage R k).dest x<x := by
      by_cases z : R.dest x=x
      · exact h x ⟨o,z⟩ (by omega)
      exact ⟨0,lt_of_le_of_ne (R.down o) z⟩
    obtain ⟨k,d⟩:=a
    exact ((stage R k).same invariant o).mp (ih _ d ((stage R k).odd o))

theorem descent_iff (R : Route) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Descent R := by
  constructor
  · intro h x f p
    obtain ⟨k,e⟩:=(at_one R f.1).mp (collatz_of_open_steps h.1 h.2 _ (by omega))
    exact ⟨k,e.trans_lt p⟩
  intro h
  apply open_steps_of_collatz
  intro x p
  exact (PowerOddNormal.same invariant p).mpr (descends h (PowerOddNormal.odd p))

#print axioms fixed
#print axioms down
#print axioms twice
#print axioms label
#print axioms across
#print axioms add_contact
#print axioms through
#print axioms retain
#print axioms monotone
#print axioms old
#print axioms retains
#print axioms includes
#print axioms persists
#print axioms contact
#print axioms closed
#print axioms finite_iff
#print axioms at_one
#print axioms descends
#print axioms descent_iff
end CollatzConjecture.PowerOddUnion
