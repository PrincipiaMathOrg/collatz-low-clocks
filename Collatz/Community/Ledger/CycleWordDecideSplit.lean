import Collatz.Community.Ledger.CycleWordDecide

/-!
# Splitting the cycle-word kernel check by prefix

`checkFrom p L s` checks all words `p ++ v` with `v` of `L` positive letters and total sum `s`.
`checkFrom_succ` splits a check on the next letter, so large checks can be spread over files.
-/

namespace CollatzConjecture.CycleWordDecideSplit

open CollatzConjecture.CycleWordDecide

/-- Check every word `p ++ v`, `v ∈ comps L (s - p.sum)`. -/
def checkFrom (p : List ℕ) (L s : ℕ) : Bool :=
  (comps L (s - p.sum)).all
    (fun w => wordNumerator (p ++ w) % cycleDenominatorNat (p ++ w) != 0)

theorem check_of_checkFrom_nil {L s : ℕ} (h : checkFrom [] L s = true) : check L s = true := by
  simpa [check, checkFrom] using h

theorem checkFrom_succ (p : List ℕ) (L s : ℕ)
    (h : ∀ a < s - p.sum, checkFrom (p ++ [a + 1]) L s = true) :
    checkFrom p (L + 1) s = true := by
  unfold checkFrom
  rw [List.all_eq_true]
  intro w hw
  simp only [comps, List.mem_flatMap, List.mem_range, List.mem_map] at hw
  obtain ⟨a, ha, v, hv, rfl⟩ := hw
  have h1 := List.all_eq_true.mp (h a ha) v (by
    simpa [List.sum_append, Nat.sub_sub] using hv)
  simpa [List.append_assoc] using h1

end CollatzConjecture.CycleWordDecideSplit
