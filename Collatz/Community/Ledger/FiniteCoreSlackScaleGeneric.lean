import Mathlib

/- Finite-core slack scale budgets (lean-f prep,
   do-not-submit until FiniteCoreSlackPartition lands).
   Consumer: Ellison finite core / slack finite checks:
   scalar rescaling, convex combinations, and averages
   of finite block families. Abstract rational algebra
   only; no external constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackScaleGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b : ι → ℚ}

/-- Scalar factor pulls out of a finite total. -/
theorem mul_sum_eq (c : ℚ) :
    c * ∑ i ∈ s, a i = ∑ i ∈ s, c * a i := by
  rw [Finset.mul_sum]

/-- Right scalar factor pulls out of a finite total. -/
theorem sum_mul_eq (c : ℚ) :
    (∑ i ∈ s, a i) * c = ∑ i ∈ s, a i * c := by
  rw [Finset.sum_mul]

/-- Nonnegative rescaling preserves a total budget. -/
theorem scale_le {c : ℚ} (hc : 0 ≤ c)
    (h : ∑ i ∈ s, a i ≤ ∑ i ∈ s, b i) :
    c * ∑ i ∈ s, a i ≤ c * ∑ i ∈ s, b i :=
  mul_le_mul_of_nonneg_left h hc

/-- Nonnegative rescaling preserves pointwise budgets in total. -/
theorem scale_pointwise_le {c : ℚ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, a i ≤ b i) :
    ∑ i ∈ s, c * a i ≤ ∑ i ∈ s, c * b i :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) hc

/-- Convex combination of two totals under one budget stays under it. -/
theorem convex_le {c d x : ℚ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d = 1)
    (ha : ∑ i ∈ s, a i ≤ x) (hb : ∑ i ∈ s, b i ≤ x) :
    c * ∑ i ∈ s, a i + d * ∑ i ∈ s, b i ≤ x := by
  calc c * ∑ i ∈ s, a i + d * ∑ i ∈ s, b i
      ≤ c * x + d * x :=
        add_le_add (mul_le_mul_of_nonneg_left ha hc)
          (mul_le_mul_of_nonneg_left hb hd)
    _ = x := by rw [← add_mul, hcd, one_mul]

/-- Average of blocks under a uniform cap is under the cap. -/
theorem average_le (hs : s.Nonempty) {c : ℚ}
    (h : ∀ i ∈ s, a i ≤ c) :
    (∑ i ∈ s, a i) / s.card ≤ c := by
  have hcard : (0 : ℚ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr hs
  rw [div_le_iff₀ hcard]
  calc ∑ i ∈ s, a i ≤ ∑ _i ∈ s, c := Finset.sum_le_sum h
    _ = s.card • c := Finset.sum_const c
    _ = c * s.card := by rw [nsmul_eq_mul, mul_comm]

/-- Uniform floor is under the average of blocks. -/
theorem le_average (hs : s.Nonempty) {c : ℚ}
    (h : ∀ i ∈ s, c ≤ a i) :
    c ≤ (∑ i ∈ s, a i) / s.card := by
  have hcard : (0 : ℚ) < s.card := by
    exact_mod_cast Finset.card_pos.mpr hs
  rw [le_div_iff₀ hcard]
  calc c * s.card = s.card • c := by rw [nsmul_eq_mul, mul_comm]
    _ = ∑ _i ∈ s, c := (Finset.sum_const c).symm
    _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum h

/-- Negation splits over a finite total. -/
theorem neg_sum_eq :
    ∑ i ∈ s, (-a i) = -∑ i ∈ s, a i := by
  simp

end Collatz.Community.Ledger.FiniteCoreSlackScaleGeneric
