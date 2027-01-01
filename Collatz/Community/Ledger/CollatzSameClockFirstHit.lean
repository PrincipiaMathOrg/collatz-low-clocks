import Collatz.Community.Ledger.CollatzSequentialRay

namespace CollatzConjecture.CollatzSameClockFirstHit

open CoefficientForms (shortcut)
open CollatzSequentialRay (state event)

/-- The ordinary shortcut orbit, with its starting value at time zero. -/
def run : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => shortcut (run k x)

/-- Exactly h ordinary steps elapse before x first reaches 1. -/
def First (x h : Nat) : Prop :=
  run h x = 1 ∧ ∀ j < h, run j x ≠ 1

private theorem run_add (k h x : Nat) : run (k+h) x = run h (run k x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih

private theorem tail {k h x y : Nat} (same : run k x = run k y) (le : k ≤ h) :
    run h x = run h y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_add, run_add, same]

private theorem transfer {k h x y : Nat} (same : run k x = run k y)
    (left : ∀ j < k, run j x ≠ 1) (right : ∀ j < k, run j y ≠ 1)
    (first : First x h) : First y h := by
  have late : k ≤ h := Nat.le_of_not_gt (fun early => left h early first.1)
  refine ⟨(tail same late).symm.trans first.1, ?_⟩
  intro j jh
  by_cases early : j < k
  · exact right j early
  · rw [← tail same (Nat.le_of_not_gt early)]
    exact first.2 j jh

/-- A common ordinary value at equal times preserves the entire first-hit
relation if neither start has reached 1 before that time. -/
theorem same_first {k x y : Nat} (same : run k x = run k y)
    (left : ∀ j < k, run j x ≠ 1) (right : ∀ j < k, run j y ≠ 1)
    (h : Nat) : First x h ↔ First y h :=
  ⟨transfer same left right, transfer same.symm right left⟩

private theorem small {x : Nat} (le : x ≤ 2) (h : Nat) : run h x ≤ 2 := by
  induction h with
  | zero => exact le
  | succ h ih =>
    change shortcut (run h x) ≤ 2
    unfold shortcut
    split <;> omega

private theorem fresh {x k : Nat} (large : 2 < run k x) :
    ∀ j < k, run j x ≠ 1 := by
  intro j earlier hit
  obtain ⟨h,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt earlier)
  rw [eq, run_add, hit] at large
  exact (Nat.not_lt_of_ge (small (by decide : 1 ≤ 2) h)) large

/-- A common value greater than 2 rules out a previous visit to 1 on either
path, since both subsequent values of the orbit of 1 are at most 2. -/
theorem first_of_large_meet {k x y : Nat} (same : run k x = run k y)
    (large : 2 < run k x) (h : Nat) : First x h ↔ First y h :=
  same_first same (fresh large) (fresh (same ▸ large)) h

/-- Add a prefix ending above 2 to an exact first-hit time of its endpoint. -/
theorem prepend {x k h : Nat} (large : 2 < run k x) (last : First (run k x) h) :
    First x (k+h) := by
  refine ⟨(run_add k h x).trans last.1, ?_⟩
  intro j earlier
  by_cases before : j < k
  · exact fresh large j before
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
    rw [run_add]
    exact last.2 r (by omega)

private theorem track {B : Nat → Nat} {s i x : Nat} (start : state B s = (i,x))
    (k : Nat) (safe : ∀ j < k, run (j+1) x ≠ 1) :
    state B (s+k) = (i,run k x) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    have prev := ih (fun j hj => safe j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have miss : shortcut (run k x) ≠ 1 := safe k (Nat.lt_succ_self k)
    change state B ((s+k)+1) = (i,shortcut (run k x))
    rw [state, prev]
    exact ite_eq_right miss

/-- A first hit after h+1 ordinary steps produces the sequential event at
s+h. At s+h+1 the state holds the next buyer at its starting value. -/
theorem record {B : Nat → Nat} {s i h : Nat} (start : state B s = (i,B i))
    (first : First (B i) (h+1)) :
    (∀ j < h, ¬event B (s+j)) ∧ event B (s+h) ∧
    state B (s+h+1) = (i+1,B (i+1)) := by
  have prefixAt (j : Nat) (le : j ≤ h) : state B (s+j) = (i,run j (B i)) :=
    track start j (fun t earlier => first.2 (t+1) (by omega))
  have hit : event B (s+h) := by
    unfold event
    rw [prefixAt h (Nat.le_refl h)]
    exact first.1
  refine ⟨?_, hit, ?_⟩
  · intro j early
    unfold event
    rw [prefixAt j (Nat.le_of_lt early)]
    exact first.2 (j+1) (by omega)
  · have last : shortcut (run h (B i)) = 1 := first.1
    simp only [state, prefixAt h (Nat.le_refl h), ite_eq_left last]

#print axioms same_first
#print axioms first_of_large_meet
#print axioms prepend
#print axioms record

end CollatzConjecture.CollatzSameClockFirstHit
