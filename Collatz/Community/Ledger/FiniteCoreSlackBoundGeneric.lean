import Mathlib

/- Finite-core slack bound budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackTelescopeGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   uniform bounds on finite block families. Abstract
   rational algebra only; no external constant, absorption
   NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackBoundGeneric

open Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι → ℚ}

/-- Uniform absolute block bound bounds the absolute total by
    count times the bound. -/
theorem abs_sum_le_card_mul {c : ℚ}
    (h : ∀ i ∈ s, |a i| ≤ c) :
    |∑ i ∈ s, a i| ≤ s.card * c := by
  calc |∑ i ∈ s, a i| ≤ ∑ i ∈ s, |a i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = s.card * c := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Uniform upper block bound bounds the total. -/
theorem sum_le_card_mul {c : ℚ} (h : ∀ i ∈ s, a i ≤ c) :
    ∑ i ∈ s, a i ≤ s.card * c := by
  calc ∑ i ∈ s, a i ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = s.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Uniform lower block bound floors the total. -/
theorem card_mul_le_sum {c : ℚ} (h : ∀ i ∈ s, c ≤ a i) :
    s.card * c ≤ ∑ i ∈ s, a i := by
  calc s.card * c = ∑ _i ∈ s, c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum h

/-- Two-sided uniform bounds sandwich the total. -/
theorem sum_between {c d : ℚ}
    (hc : ∀ i ∈ s, c ≤ a i) (hd : ∀ i ∈ s, a i ≤ d) :
    s.card * c ≤ ∑ i ∈ s, a i ∧ ∑ i ∈ s, a i ≤ s.card * d :=
  ⟨card_mul_le_sum hc, sum_le_card_mul hd⟩

/-- Nonnegative blocks under a uniform cap have total between
    zero and count times the cap. -/
theorem sum_nonneg_le_card_mul {c : ℚ}
    (h0 : ∀ i ∈ s, 0 ≤ a i) (hc : ∀ i ∈ s, a i ≤ c) :
    0 ≤ ∑ i ∈ s, a i ∧ ∑ i ∈ s, a i ≤ s.card * c :=
  ⟨Finset.sum_nonneg h0, sum_le_card_mul hc⟩

/-- A single block is at most the absolute total plus the
    absolute complementary total, via the triangle split. -/
theorem abs_single_le {i : ι} (hi : i ∈ s) :
    |a i| ≤ |∑ j ∈ s, a j| + ∑ j ∈ s.erase i, |a j| := by
  have hsplit : ∑ j ∈ s, a j = a i + ∑ j ∈ s.erase i, a j :=
    (Finset.add_sum_erase s a hi).symm
  have h1 : a i = (∑ j ∈ s, a j) - ∑ j ∈ s.erase i, a j := by
    rw [hsplit]; ring
  calc |a i| = |(∑ j ∈ s, a j) - ∑ j ∈ s.erase i, a j| := by rw [h1]
    _ ≤ |∑ j ∈ s, a j| + |∑ j ∈ s.erase i, a j| := abs_sub _ _
    _ ≤ |∑ j ∈ s, a j| + ∑ j ∈ s.erase i, |a j| := by
        have := Finset.abs_sum_le_sum_abs a (s.erase i)
        linarith

/-- Empty family total is zero. -/
theorem sum_empty_eq : ∑ i ∈ (∅ : Finset ι), a i = 0 :=
  Finset.sum_empty

/-- Singleton family total is the single block. -/
theorem sum_singleton_eq (i : ι) :
    ∑ j ∈ ({i} : Finset ι), a j = a i :=
  Finset.sum_singleton a i

end Collatz.Community.Ledger.FiniteCoreSlackBoundGeneric
