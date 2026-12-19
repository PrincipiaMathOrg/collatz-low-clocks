import Collatz.Community.Ledger.CollatzCoefficientForms

namespace CollatzConjecture.FirstEntry

open CoefficientForms (shortcut)

/-- Finite forward entry in a chosen set. -/
inductive Enters (T : Nat → Nat) (D : Nat → Prop) : Nat → Prop where
  | here {n} : D n → Enters T D n
  | before {n} : Enters T D (T n) → Enters T D n

section
variable (T : Nat → Nat) (D : Nat → Prop) [DecidablePred D]

def outside (n : Nat) : Nat := if D n then 0 else 1

def source (n : Nat) : Nat := if ¬D n ∧ D (T n) then 1 else 0

def Solution (f : Nat → Nat) : Prop :=
  (∀ n, D n → f n = 0) ∧ ∀ n, f n = source T D n + f (T n)

noncomputable def leastValue (n : Nat) : Nat := by
  classical
  exact if Enters T D n then outside D n else 0

theorem outside_solves (closed : ∀ n, D n → D (T n)) :
    Solution T D (outside D) := by
  constructor
  · intro n h
    simp [outside, h]
  · intro n
    by_cases h : D n
    · simp [outside, source, h, closed n h]
    · by_cases ht : D (T n) <;> simp [outside, source, h, ht]

omit [DecidablePred D] in
private theorem enters_next (closed : ∀ n, D n → D (T n)) {n}
    (hn : Enters T D n) : Enters T D (T n) := by
  cases hn with
  | here h => exact .here (closed _ h)
  | before h => exact h

theorem least_solves (closed : ∀ n, D n → D (T n)) :
    Solution T D (leastValue T D) := by
  classical
  constructor
  · intro n hn
    simp [leastValue, Enters.here hn, outside, hn]
  · intro n
    by_cases h : Enters T D n
    · simpa [leastValue, h, enters_next T D closed h] using (outside_solves T D closed).2 n
    · have hn : ¬ Enters T D (T n) := fun h' => h (.before h')
      have hd : ¬ D (T n) := fun h' => hn (.here h')
      simp [leastValue, h, hn, source, hd]

theorem forced_on_entry (closed : ∀ n, D n → D (T n)) {f}
    (hf : Solution T D f) {n} (hn : Enters T D n) : f n = outside D n := by
  induction hn with
  | here h => rw [hf.1 _ h]; simp [outside, h]
  | before _ ih => rw [hf.2 _, ih, ← (outside_solves T D closed).2 _]

theorem least_of_solutions (closed : ∀ n, D n → D (T n)) {f}
    (hf : Solution T D f) (n : Nat) : leastValue T D n ≤ f n := by
  classical
  by_cases h : Enters T D n
  · simp [leastValue, h, forced_on_entry T D closed hf h]
  · simp [leastValue, h]

theorem outside_is_least_at_iff (n : Nat) :
    outside D n = leastValue T D n ↔ Enters T D n := by
  classical
  by_cases h : Enters T D n
  · simp [leastValue, h]
  · have hd : ¬D n := fun h' => h (.here h')
    simp [leastValue, outside, h, hd]
end

private def forward (n : Nat) : Nat → Nat
  | 0 => n
  | h+1 => shortcut (forward n h)

private theorem carries {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcut n)) (n h) :
    P n ↔ P (forward n h) := by
  induction h with
  | zero => exact Iff.rfl
  | succ h ih => exact ih.trans (inv _)

set_option maxRecDepth 4096 in
theorem ray29_entries :
    forward 31752357035410 339 = 5 ∧ forward (9*31752357035410-1) 168 = 341 ∧
    forward 31752357035410 343 = 1 ∧ forward (9*31752357035410-1) 178 = 1 := by
  decide +kernel

theorem ray29_paid {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcut n)) :
    P 31752357035410 ↔ P (9*31752357035410-1) := by
  have l := carries inv 31752357035410 343
  have r := carries inv (9*31752357035410-1) 178
  rw [ray29_entries.2.2.1] at l
  rw [ray29_entries.2.2.2] at r
  exact l.trans r.symm

#print axioms least_of_solutions
#print axioms outside_is_least_at_iff
#print axioms ray29_paid

end CollatzConjecture.FirstEntry
