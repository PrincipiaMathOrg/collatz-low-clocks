import Collatz.Community.Ledger.WeakMergedQ

/-! WeakMerged termination-equivalence (thinking-k a068 slice12,
note n-1802971304). If the `B` arm reaches the `{1, 2}` cycle,
then `WeakMerged B` holds iff the `9*B-1` arm also reaches
`{1, 2}`: there is no finite-prefix shortcut for terminating
`B`. The genuinely weaker route is label-graph Path
connectivity, not WeakMerged alone. Below/shapes/counting are
NOT established here. -/

namespace CollatzConjecture.WeakMergedTermination

open CollatzConjecture.WeakMergedQ (WeakMerged
  weakMerged_of_both_mem_pair)

/-- The `{1, 2}` cycle is closed under iteration. -/
theorem mem_pair_iterate {x : ℕ} (hx : x = 1 ∨ x = 2) :
    ∀ k : ℕ, shortcutStep^[k] x = 1 ∨ shortcutStep^[k] x = 2 := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

/-- Forward: terminating `B` plus WeakMerged forces the other
arm to reach `{1, 2}`. -/
theorem other_mem_pair_of_weakMerged {B : ℕ} {i : ℕ}
    (hi : shortcutStep^[i] B = 1 ∨ shortcutStep^[i] B = 2)
    (h : WeakMerged B) :
    ∃ j, shortcutStep^[j] (9 * B - 1) = 1 ∨
      shortcutStep^[j] (9 * B - 1) = 2 := by
  obtain ⟨i', j, hm⟩ := h
  by_cases hle : i' ≤ i
  · refine ⟨j + (i - i'), ?_⟩
    have hsplit : shortcutStep^[i] B =
        shortcutStep^[i - i'] (shortcutStep^[i'] B) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    have : shortcutStep^[j + (i - i')] (9 * B - 1) =
        shortcutStep^[i] B := by
      have hadd : j + (i - i') = (i - i') + j := by omega
      rw [hadd, Function.iterate_add_apply, ← hm, ← hsplit]
    rw [this]; exact hi
  · refine ⟨j, ?_⟩
    have hsplit : shortcutStep^[i'] B =
        shortcutStep^[i' - i] (shortcutStep^[i] B) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    have hmem := mem_pair_iterate hi (i' - i)
    rw [← hsplit] at hmem
    rw [← hm]; exact hmem

/-- Termination-equivalence: for `B` reaching `{1, 2}`,
WeakMerged iff the `9*B-1` arm reaches `{1, 2}`. -/
theorem weakMerged_iff_other_mem_pair {B : ℕ} {i : ℕ}
    (hi : shortcutStep^[i] B = 1 ∨ shortcutStep^[i] B = 2) :
    WeakMerged B ↔
      ∃ j, shortcutStep^[j] (9 * B - 1) = 1 ∨
        shortcutStep^[j] (9 * B - 1) = 2 := by
  constructor
  · exact other_mem_pair_of_weakMerged hi
  · rintro ⟨j, hj⟩
    exact weakMerged_of_both_mem_pair hi hj

/-- Contrapositive consumer form: terminating `B` with
`¬ WeakMerged B` forces the other arm never to reach `{1, 2}`. -/
theorem other_never_mem_pair_of_not_weakMerged {B : ℕ} {i : ℕ}
    (hi : shortcutStep^[i] B = 1 ∨ shortcutStep^[i] B = 2)
    (h : ¬ WeakMerged B) :
    ∀ j, shortcutStep^[j] (9 * B - 1) ≠ 1 ∧
      shortcutStep^[j] (9 * B - 1) ≠ 2 := by
  intro j
  constructor <;> intro hj
  · exact h (weakMerged_of_both_mem_pair hi (Or.inl hj))
  · exact h (weakMerged_of_both_mem_pair hi (Or.inr hj))

#print axioms mem_pair_iterate
#print axioms other_never_mem_pair_of_not_weakMerged
#print axioms other_mem_pair_of_weakMerged
#print axioms weakMerged_iff_other_mem_pair

end CollatzConjecture.WeakMergedTermination
