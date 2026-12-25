import Mathlib

/- Anchor family cover unmarked owner complement: owner slice.
Fourth staged slice of lean-5c6af686802e, deepening AnchorCoverCore,
AnchorDescentCore and AnchorBudgetCore. Concrete signed centres,
remaining z masks, exact clocks/stock, literal marked price and the
actual owner assignment are NOT established here. This file proves
abstract owner-complement arithmetic: a cover split into marked and
unmarked parts has unmarked count equal to total minus marked; two
disjoint owner classes covering a finite set have cardinalities summing
to the total; an owner class contained in the unmarked complement is
disjoint from the marked class; strict-descent iterates are monotone in
the step count. Collatz is not proved; neither open step
(noDivergentOrbit, noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.AnchorOwnerCore

/-- Unmarked complement count: marked plus unmarked equals total, so
unmarked is total minus marked. -/
theorem unmarked_eq_total_sub_marked {marked unmarked total : ℕ}
    (h : marked + unmarked = total) :
    unmarked = total - marked := by omega

/-- If the marked class is the whole total, the unmarked complement
is empty. -/
theorem unmarked_eq_zero_of_marked_eq_total {marked unmarked total : ℕ}
    (h : marked + unmarked = total) (hm : marked = total) :
    unmarked = 0 := by omega

/-- Two disjoint owner classes covering a finite set: cardinalities
sum to the cardinality of the whole set. -/
theorem owner_card_add {α : Type*} [DecidableEq α]
    {s a b : Finset α} (hdisj : Disjoint a b) (hcov : a ∪ b = s) :
    a.card + b.card = s.card := by
  rw [← hcov]
  exact (Finset.card_union_of_disjoint hdisj).symm

/-- An owner class inside the complement of the marked class is
disjoint from the marked class. -/
theorem owner_disjoint_marked {α : Type*} [DecidableEq α]
    {s marked owner : Finset α} (h : owner ⊆ s \ marked) :
    Disjoint owner marked := by
  rw [Finset.disjoint_left]
  intro x hx hxm
  have hx' := h hx
  rw [Finset.mem_sdiff] at hx'
  exact hx'.2 hxm

/-- Complement cardinality: marked inside the whole set leaves
total minus marked unmarked elements. -/
theorem sdiff_card {α : Type*} [DecidableEq α]
    {s marked : Finset α} (h : marked ⊆ s) :
    (s \ marked).card = s.card - marked.card := by
  have h1 : (s \ marked) ∪ marked = s := Finset.sdiff_union_of_subset h
  have h2 : Disjoint (s \ marked) marked := Finset.disjoint_sdiff.symm
  have h3 := Finset.card_union_of_disjoint h2
  rw [h1] at h3
  have h4 := Finset.card_le_card h
  omega

/-- Strict-descent iterates decrease with more steps: the iterate at
a later step is at most the iterate at an earlier step. -/
theorem descent_iterate_antitone {f : ℕ → ℕ}
    (h : ∀ x, 0 < x → f x < x) (h0 : f 0 = 0)
    (x : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    f^[n] x ≤ f^[m] x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm m k, Function.iterate_add_apply]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hy : 0 < f^[k] (f^[m] x)
    · have hlt := h _ hy
      omega
    · simp only [not_lt, Nat.le_zero] at hy
      rw [hy, h0]
      exact Nat.zero_le _

/-- Owner budget split: two nonnegative owner shares bounded by the
total leave a nonnegative remainder share. -/
theorem owner_shares_le_total {a b total : ℕ}
    (h : a + b ≤ total) : a ≤ total ∧ b ≤ total := by omega

end CollatzConjecture.AnchorOwnerCore
