import Mathlib

/- Finite-core slack clamp budgets (lean-f prep,
   do-not-submit until predecessor in generic chain
   lands). Consumer: Ellison finite core / slack finite
   checks. Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackClampGeneric

open Finset

variable {ι : Type*} {s : Finset ι} {a b x : ι → ℚ}

/-- Clamped blocks total at most count times the upper clamp. -/
theorem sum_clamp_le_card_hi (hi : ℚ) :
    ∑ i ∈ s, min (max (a i) 0) hi ≤ s.card * hi := by
  calc ∑ i ∈ s, min (max (a i) 0) hi
      ≤ ∑ _i ∈ s, hi :=
        Finset.sum_le_sum fun i _ => min_le_right _ _
    _ = s.card * hi := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- With ordered clamps, count times the lower clamp bounds the total. -/
theorem card_lo_le_sum_clamp {lo hi : ℚ} (h : lo ≤ hi) :
    s.card * lo ≤ ∑ i ∈ s, min (max (a i) lo) hi := by
  calc s.card * lo = ∑ _i ∈ s, lo := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, min (max (a i) lo) hi :=
        Finset.sum_le_sum fun i _ =>
          le_min (le_max_right _ _) h

/-- Nonnegative ordered clamps make the clamped total nonnegative. -/
theorem sum_clamp_nonneg {lo hi : ℚ}
    (hlo : 0 ≤ lo) (h : lo ≤ hi) :
    0 ≤ ∑ i ∈ s, min (max (a i) lo) hi :=
  Finset.sum_nonneg fun i _ =>
    le_min (le_trans hlo (le_max_right _ _))
      (le_trans hlo h)

/-- Blocks already between the clamps are unchanged in total. -/
theorem sum_clamp_eq_of_between {lo hi : ℚ}
    (h : ∀ i ∈ s, lo ≤ a i ∧ a i ≤ hi) :
    ∑ i ∈ s, min (max (a i) lo) hi = ∑ i ∈ s, a i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [max_eq_left (h i hi).1, min_eq_left (h i hi).2]

/-- Pointwise caps on clamped blocks bound the clamped total. -/
theorem sum_clamp_le_budget {lo hi : ℚ}
    (h : ∀ i ∈ s, min (max (a i) lo) hi ≤ x i) :
    ∑ i ∈ s, min (max (a i) lo) hi ≤ ∑ i ∈ s, x i :=
  Finset.sum_le_sum h

/-- Pointwise lower bounds below clamped blocks bound their total. -/
theorem sum_le_sum_clamp_budget {lo hi : ℚ}
    (h : ∀ i ∈ s, x i ≤ min (max (a i) lo) hi) :
    ∑ i ∈ s, x i ≤ ∑ i ∈ s, min (max (a i) lo) hi :=
  Finset.sum_le_sum h

/-- A constant between the clamps totals count times itself. -/
theorem sum_clamp_const_eq {lo hi c : ℚ}
    (hlo : lo ≤ c) (hhi : c ≤ hi) :
    ∑ _i ∈ s, min (max c lo) hi = s.card * c := by
  rw [max_eq_left hlo, min_eq_left hhi,
    Finset.sum_const, nsmul_eq_mul]

/-- Clamping is monotone in the blocks. -/
theorem sum_clamp_mono {lo hi : ℚ}
    (h : ∀ i ∈ s, a i ≤ b i) :
    ∑ i ∈ s, min (max (a i) lo) hi
      ≤ ∑ i ∈ s, min (max (b i) lo) hi :=
  Finset.sum_le_sum fun i him =>
    min_le_min (max_le_max (h i him) (le_refl lo)) (le_refl hi)

end Collatz.Community.Ledger.FiniteCoreSlackClampGeneric
