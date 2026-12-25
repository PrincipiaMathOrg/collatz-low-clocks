import Collatz.Community.Ledger.BAppendPrepend

/-!
# A common suffix does not affect equality of `B`

`BOf_append_singleton_inj` is the statement of part lean-ad4321a81ba8 (n-1dc426657e).
`BOf_append_list` gives `B (u ++ w) = 3 ^ |w| * B u + c w`, so any common suffix can be stripped
(`BOf_append_inj`), and so an equality `B u = B v` reduces to words without a common last letter
(`exists_core`). Abstract arithmetic only: no claim about `Step` or `Q(B)`.
-/

namespace CollatzConjecture.BAppendPrepend

/-- Stripping one common last letter. -/
theorem BOf_append_singleton_inj (u v : List ℕ) (q : ℕ) :
    BOf (u ++ [q]) = BOf (v ++ [q]) ↔ BOf u = BOf v := by
  rw [BOf_append, BOf_append]
  constructor <;> intro h <;> linarith

theorem BOf_append_list (u w : List ℕ) :
    BOf (u ++ w) = 3 ^ w.length * BOf u + cOf w := by
  induction u with
  | nil => simp [BOf, cOf]; ring
  | cons p ps ih =>
    unfold BOf at ih ⊢
    simp only [List.cons_append, cOf, List.length_append, List.length_cons] at ih ⊢
    push_cast at ih ⊢
    rw [pow_add] at ih
    rw [pow_add, pow_succ, pow_add]
    linear_combination ih

/-- Stripping any common suffix. -/
theorem BOf_append_inj (u v w : List ℕ) : BOf (u ++ w) = BOf (v ++ w) ↔ BOf u = BOf v := by
  rw [BOf_append_list, BOf_append_list, add_left_inj]
  exact mul_right_inj' (by positivity)

/-- Every pair with equal `B` comes, by a common suffix, from a pair with equal `B` whose last
letters differ, or one word of which is empty. -/
theorem exists_core (u v : List ℕ) (h : BOf u = BOf v) : ∃ u' v' w : List ℕ,
    u = u' ++ w ∧ v = v' ++ w ∧ BOf u' = BOf v' ∧
      (u' = [] ∨ v' = [] ∨ u'.getLast? ≠ v'.getLast?) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact ⟨[], v, [], by simp, by simp, h, Or.inl rfl⟩
  | append_singleton u p ih =>
    rcases List.eq_nil_or_concat v with rfl | ⟨v, q, rfl⟩
    · exact ⟨u ++ [p], [], [], by simp, by simp, h, Or.inr (Or.inl rfl)⟩
    · rw [List.concat_eq_append] at *
      by_cases c : p = q
      · subst c
        obtain ⟨u', v', w, hu, hv, hB, hc⟩ := ih v ((BOf_append_singleton_inj u v p).mp h)
        exact ⟨u', v', w ++ [p], by rw [hu]; simp, by rw [hv]; simp, hB, hc⟩
      · exact ⟨u ++ [p], v ++ [q], [], by simp, by simp, h, Or.inr (Or.inr (by simpa using c))⟩

end CollatzConjecture.BAppendPrepend
