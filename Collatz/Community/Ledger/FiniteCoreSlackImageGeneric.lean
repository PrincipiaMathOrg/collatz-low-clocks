import Mathlib

/- Finite-core slack image/relabeling budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackPairGeneric lands).
   Consumer: Ellison finite core / slack finite checks:
   relabeled finite block families. Abstract rational
   algebra only; no external constant, absorption NOT
   asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackImageGeneric

open Finset

variable {ι κ : Type*} [DecidableEq κ] {s : Finset ι}
  {f : ι → κ} {a : κ → ℚ}

/-- Relabeling by an injective map preserves the total. -/
theorem sum_image_eq (hf : Set.InjOn f s) :
    ∑ j ∈ s.image f, a j = ∑ i ∈ s, a (f i) :=
  Finset.sum_image (fun x hx y hy h => hf hx hy h)

/-- Relabeling cannot increase the block count. -/
theorem card_image_le : (s.image f).card ≤ s.card :=
  Finset.card_image_le

/-- Injective relabeling preserves the block count. -/
theorem card_image_eq (hf : Set.InjOn f s) :
    (s.image f).card = s.card :=
  Finset.card_image_of_injOn hf

/-- Image total of nonnegative blocks is nonnegative. -/
theorem sum_image_nonneg (h : ∀ j ∈ s.image f, 0 ≤ a j) :
    0 ≤ ∑ j ∈ s.image f, a j :=
  Finset.sum_nonneg h

/-- Image total inherits a budget under injective relabeling. -/
theorem sum_image_le_budget (hf : Set.InjOn f s) {x : ℚ}
    (hx : ∑ i ∈ s, a (f i) ≤ x) :
    ∑ j ∈ s.image f, a j ≤ x := by
  rw [sum_image_eq hf]; exact hx

/-- Pointwise caps bound the image total by count times cap. -/
theorem sum_image_le_card_mul {c : ℚ}
    (h : ∀ j ∈ s.image f, a j ≤ c) :
    ∑ j ∈ s.image f, a j ≤ (s.image f).card * c := by
  calc ∑ j ∈ s.image f, a j
      ≤ ∑ _j ∈ s.image f, c := Finset.sum_le_sum h
    _ = (s.image f).card * c := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Absolute image total is at most the sum of absolutes. -/
theorem abs_sum_image_le :
    |∑ j ∈ s.image f, a j| ≤ ∑ j ∈ s.image f, |a j| :=
  Finset.abs_sum_le_sum_abs a (s.image f)

/-- Constant blocks over an image family. -/
theorem sum_image_const (c : ℚ) :
    ∑ _j ∈ s.image f, c = (s.image f).card * c := by
  rw [Finset.sum_const, nsmul_eq_mul]

end Collatz.Community.Ledger.FiniteCoreSlackImageGeneric
