import Mathlib

/-!
The ordinary and shortcut maps can have different predecessor sets for
an individual even target. This is a source-audit counterexample only.
Hosted check b33461bb324848ce5e3c61038d398131; standard axioms only.
-/

namespace CollatzInputAudit
def ordinary (n : ℕ) : ℕ := if n % 2 = 0 then n/2 else 3*n+1
def shortcut (n : ℕ) : ℕ := if n % 2 = 0 then n/2 else (3*n+1)/2

theorem shortcut_five_invariant (k : ℕ) :
    shortcut^[k] 5 ∈ ([1,2,4,5,8] : List ℕ) := by
  have hclosed : ∀ n : ℕ, n ∈ ([1,2,4,5,8] : List ℕ) →
      shortcut n ∈ ([1,2,4,5,8] : List ℕ) := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hclosed _ ih

theorem ordinary_shortcut_predecessors_differ :
    (∃ k : ℕ, ordinary^[k] 5 = 16) ∧
      ¬ (∃ k : ℕ, shortcut^[k] 5 = 16) := by
  constructor
  · exact ⟨1, by decide⟩
  · rintro ⟨k,hk⟩
    have hm := shortcut_five_invariant k
    rw [hk] at hm
    norm_num at hm

#print axioms ordinary_shortcut_predecessors_differ
end CollatzInputAudit
