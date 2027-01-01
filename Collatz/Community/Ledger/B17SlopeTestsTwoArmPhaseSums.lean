import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseFinsets

/-!
# B17 slope tests: weighted phase sums in a horizon window

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices counted arm phases in a
horizon window `J < L ≤ K` and identified the phase finsets.
Here an arbitrary nonnegative weight `f : ℕ → ℕ` is summed
over each phase: the window sum splits over the
neither / exactly-one / both partition, the arm sums satisfy
inclusion-exclusion against either and both, and every phase
sum is bounded by the window sum.  This is not another fixed
moment: the uniform-power slice closed that family, and `f`
here is arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- sum_Ioc_eq_neither_add_exactlyOne_add_both. -/
theorem sum_Ioc_eq_neither_add_exactlyOne_add_both {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ Finset.Ioc J K, f L = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L := by
  nth_rewrite 1 [Ioc_eq_union_neither_exactlyOne_both]
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨disjoint_filter_neither_both_Ioc, disjoint_filter_exactlyOne_both_Ioc⟩),
      Finset.sum_union disjoint_filter_neither_exactlyOne_Ioc]

/-- sum_either_eq_exactlyOne_add_both. -/
theorem sum_either_eq_exactlyOne_add_both {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L := by
  rw [filter_eitherCertThrough_Ioc_eq_union_exactlyOne_both,
    Finset.sum_union disjoint_filter_exactlyOne_both_Ioc]

/-- sum_exactlyOne_eq_arm1Only_add_arm2Only. -/
theorem sum_exactlyOne_eq_arm1Only_add_arm2Only {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L := by
  rw [filter_exactlyOneCertThrough_Ioc_eq_union_only,
    Finset.sum_union disjoint_filter_arm1Only_arm2Only_Ioc]

/-- sum_arm1_eq_arm1Only_add_both. -/
theorem sum_arm1_eq_arm1Only_add_both {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L := by
  rw [filter_arm1CertThrough_Ioc_eq_union_only_both,
    Finset.sum_union disjoint_filter_arm1Only_both_Ioc]

/-- sum_arm2_eq_arm2Only_add_both. -/
theorem sum_arm2_eq_arm2Only_add_both {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L := by
  rw [filter_arm2CertThrough_Ioc_eq_union_only_both,
    Finset.sum_union disjoint_filter_arm2Only_both_Ioc]

/-- sum_either_eq_arm1Only_add_arm2Only_add_both. -/
theorem sum_either_eq_arm1Only_add_arm2Only_add_both {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L := by
  rw [sum_either_eq_exactlyOne_add_both,
    sum_exactlyOne_eq_arm1Only_add_arm2Only]

/-- sum_arm1_add_arm2_eq_either_add_both. -/
theorem sum_arm1_add_arm2_eq_either_add_both {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L := by
  rw [sum_arm1_eq_arm1Only_add_both, sum_arm2_eq_arm2Only_add_both,
    sum_either_eq_arm1Only_add_arm2Only_add_both]; ring

/-- sum_arm1_add_arm2_eq_exactlyOne_add_two_both. -/
theorem sum_arm1_add_arm2_eq_exactlyOne_add_two_both {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L + 2 * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L := by
  rw [sum_arm1_add_arm2_eq_either_add_both,
    sum_either_eq_exactlyOne_add_both]; ring

/-- sum_neither_add_either_eq_Ioc. -/
theorem sum_neither_add_either_eq_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = ∑ L ∈ Finset.Ioc J K, f L := by
  rw [sum_either_eq_exactlyOne_add_both,
    sum_Ioc_eq_neither_add_exactlyOne_add_both]; ring

/-- sum_arm1_le_sum_Ioc. -/
theorem sum_arm1_le_sum_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ ∑ L ∈ Finset.Ioc J K, f L := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x _ _; exact Nat.zero_le _

/-- sum_arm2_le_sum_Ioc. -/
theorem sum_arm2_le_sum_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ ∑ L ∈ Finset.Ioc J K, f L := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x _ _; exact Nat.zero_le _

/-- sum_either_le_sum_Ioc. -/
theorem sum_either_le_sum_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ ∑ L ∈ Finset.Ioc J K, f L := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x _ _; exact Nat.zero_le _

/-- sum_both_le_sum_Ioc. -/
theorem sum_both_le_sum_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ ∑ L ∈ Finset.Ioc J K, f L := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x _ _; exact Nat.zero_le _

/-- sum_neither_le_sum_Ioc. -/
theorem sum_neither_le_sum_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ ∑ L ∈ Finset.Ioc J K, f L := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x _ _; exact Nat.zero_le _

/-- sum_exactlyOne_le_sum_Ioc. -/
theorem sum_exactlyOne_le_sum_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ ∑ L ∈ Finset.Ioc J K, f L := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x _ _; exact Nat.zero_le _

/-- sum_arm1Only_le_sum_Ioc. -/
theorem sum_arm1Only_le_sum_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ ∑ L ∈ Finset.Ioc J K, f L := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x _ _; exact Nat.zero_le _

/-- sum_arm2Only_le_sum_Ioc. -/
theorem sum_arm2Only_le_sum_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ ∑ L ∈ Finset.Ioc J K, f L := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact (Finset.mem_filter.mp hx).1
  · intro x _ _; exact Nat.zero_le _

/-- Concrete-parameter window weighted-sum partition. -/
theorem sum_Ioc_eq_neither_add_exactlyOne_add_both_param
    {low t J K : ℕ} {f : ℕ → ℕ} :
    ∑ L ∈ Finset.Ioc J K, f L =
      (∑ L ∈ Finset.filter
          (fun L => NeitherCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K), f L) +
      (∑ L ∈ Finset.filter
          (fun L => ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K), f L) +
      (∑ L ∈ Finset.filter
          (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K), f L) :=
  sum_Ioc_eq_neither_add_exactlyOne_add_both

end B17SlopeTests

#print axioms B17SlopeTests.sum_Ioc_eq_neither_add_exactlyOne_add_both
#print axioms B17SlopeTests.sum_either_eq_exactlyOne_add_both
#print axioms B17SlopeTests.sum_exactlyOne_eq_arm1Only_add_arm2Only
#print axioms B17SlopeTests.sum_arm1_eq_arm1Only_add_both
#print axioms B17SlopeTests.sum_arm2_eq_arm2Only_add_both
#print axioms B17SlopeTests.sum_either_eq_arm1Only_add_arm2Only_add_both
#print axioms B17SlopeTests.sum_arm1_add_arm2_eq_either_add_both
#print axioms B17SlopeTests.sum_arm1_add_arm2_eq_exactlyOne_add_two_both
#print axioms B17SlopeTests.sum_neither_add_either_eq_Ioc
#print axioms B17SlopeTests.sum_arm1_le_sum_Ioc
#print axioms B17SlopeTests.sum_arm2_le_sum_Ioc
#print axioms B17SlopeTests.sum_either_le_sum_Ioc
#print axioms B17SlopeTests.sum_both_le_sum_Ioc
#print axioms B17SlopeTests.sum_neither_le_sum_Ioc
#print axioms B17SlopeTests.sum_exactlyOne_le_sum_Ioc
#print axioms B17SlopeTests.sum_arm1Only_le_sum_Ioc
#print axioms B17SlopeTests.sum_arm2Only_le_sum_Ioc
#print axioms B17SlopeTests.sum_Ioc_eq_neither_add_exactlyOne_add_both_param
