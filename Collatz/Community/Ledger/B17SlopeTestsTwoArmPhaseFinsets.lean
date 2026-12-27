import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmDurationDifferences

/-!
# B17 slope tests: phase finsets in a horizon window

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices counted arm phases in a
horizon window `J < L ≤ K`.  Here the phase finsets themselves
are identified: both is the intersection of the arm finsets,
either their union, exactly-one the union of the only-phase
finsets (equivalently either minus both), neither the window
minus either, and the window partitions into the pairwise
disjoint neither, exactly-one and both finsets.  This is not
another fixed moment: the uniform-power slice closed that
family.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Both-phase window finset is intersection of arm finsets. -/
theorem filter_bothCertThrough_Ioc_eq_inter {r J K : ℕ} :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)) ∩ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Either-phase window finset is union of arm finsets. -/
theorem filter_eitherCertThrough_Ioc_eq_union {r J K : ℕ} :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)) ∪ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Exactly-one window finset is union of only-phase finsets. -/
theorem filter_exactlyOneCertThrough_Ioc_eq_union_only {r J K : ℕ} :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)) ∪ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Exactly-one window finset is either minus both. -/
theorem filter_exactlyOneCertThrough_Ioc_eq_sdiff {r J K : ℕ} :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)) \ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Arm1-only window finset is arm1 minus arm2. -/
theorem filter_arm1OnlyCertThrough_Ioc_eq_sdiff {r J K : ℕ} :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)) \ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Arm2-only window finset is arm2 minus arm1. -/
theorem filter_arm2OnlyCertThrough_Ioc_eq_sdiff {r J K : ℕ} :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)) \ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Neither window finset is window minus either. -/
theorem filter_neitherCertThrough_Ioc_eq_sdiff {r J K : ℕ} :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)) = Finset.Ioc J K \ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Neither window finset is intersection of arm complements in window. -/
theorem filter_neitherCertThrough_Ioc_eq_inter_sdiff {r J K : ℕ} :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)) = (Finset.Ioc J K \ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K))) ∩ (Finset.Ioc J K \ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K))) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Arm1 window finset splits as arm1-only union both. -/
theorem filter_arm1CertThrough_Ioc_eq_union_only_both {r J K : ℕ} :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)) ∪ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Arm2 window finset splits as arm2-only union both. -/
theorem filter_arm2CertThrough_Ioc_eq_union_only_both {r J K : ℕ} :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)) ∪ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Either window finset splits as exactly-one union both. -/
theorem filter_eitherCertThrough_Ioc_eq_union_exactlyOne_both {r J K : ℕ} :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)) ∪ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Window finset partitions as neither union exactly-one union both. -/
theorem Ioc_eq_union_neither_exactlyOne_both {r J K : ℕ} :
    Finset.Ioc J K = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)) ∪ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)) ∪ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Ioc]
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough]
  tauto

/-- Neither and exactly-one window finsets are disjoint. -/
theorem disjoint_filter_neither_exactlyOne_Ioc {r J K : ℕ} :
    Disjoint (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)) (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hy
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx hy
  tauto

/-- Neither and both window finsets are disjoint. -/
theorem disjoint_filter_neither_both_Ioc {r J K : ℕ} :
    Disjoint (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)) (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hy
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx hy
  tauto

/-- Exactly-one and both window finsets are disjoint. -/
theorem disjoint_filter_exactlyOne_both_Ioc {r J K : ℕ} :
    Disjoint (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)) (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hy
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx hy
  tauto

/-- Arm1-only and arm2-only window finsets are disjoint. -/
theorem disjoint_filter_arm1Only_arm2Only_Ioc {r J K : ℕ} :
    Disjoint (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)) (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hy
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx hy
  tauto

/-- Arm1-only and both window finsets are disjoint. -/
theorem disjoint_filter_arm1Only_both_Ioc {r J K : ℕ} :
    Disjoint (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)) (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hy
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx hy
  tauto

/-- Arm2-only and both window finsets are disjoint. -/
theorem disjoint_filter_arm2Only_both_Ioc {r J K : ℕ} :
    Disjoint (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)) (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hy
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx hy
  tauto

/-- Neither and either window finsets are disjoint. -/
theorem disjoint_filter_neither_either_Ioc {r J K : ℕ} :
    Disjoint (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)) (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hy
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx hy
  tauto

/-- Both window finset is subset of arm1. -/
theorem filter_both_subset_arm1_Ioc {r J K : ℕ} :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) ⊆ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)) := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx ⊢
  tauto

/-- Both window finset is subset of arm2. -/
theorem filter_both_subset_arm2_Ioc {r J K : ℕ} :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)) ⊆ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)) := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx ⊢
  tauto

/-- Arm1 window finset is subset of either. -/
theorem filter_arm1_subset_either_Ioc {r J K : ℕ} :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)) ⊆ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)) := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx ⊢
  tauto

/-- Arm2 window finset is subset of either. -/
theorem filter_arm2_subset_either_Ioc {r J K : ℕ} :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)) ⊆ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)) := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx ⊢
  tauto

/-- Arm1-only window finset is subset of exactly-one. -/
theorem filter_arm1Only_subset_exactlyOne_Ioc {r J K : ℕ} :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)) ⊆ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)) := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx ⊢
  tauto

/-- Arm2-only window finset is subset of exactly-one. -/
theorem filter_arm2Only_subset_exactlyOne_Ioc {r J K : ℕ} :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)) ⊆ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)) := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx ⊢
  tauto

/-- Exactly-one window finset is subset of either. -/
theorem filter_exactlyOne_subset_either_Ioc {r J K : ℕ} :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)) ⊆ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)) := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx ⊢
  tauto

/-- Neither window finset is subset of window. -/
theorem filter_neither_subset_Ioc {r J K : ℕ} :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)) ⊆ Finset.Ioc J K := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
  simp only [Arm1CertThrough, Arm2CertThrough, EitherCertThrough, BothCertThrough, NeitherCertThrough, ExactlyOneCertThrough, Arm1OnlyCertThrough, Arm2OnlyCertThrough] at hx ⊢
  tauto

/-- Concrete-parameter form: window partition for the B17 residue. -/
theorem Ioc_eq_union_neither_exactlyOne_both_param
    {low t J K : ℕ} :
    Finset.Ioc J K =
      (Finset.filter
          (fun L => NeitherCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)) ∪
        (Finset.filter
          (fun L => ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)) ∪
        (Finset.filter
          (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)) :=
  Ioc_eq_union_neither_exactlyOne_both

end B17SlopeTests
#print axioms B17SlopeTests.filter_bothCertThrough_Ioc_eq_inter
#print axioms B17SlopeTests.filter_eitherCertThrough_Ioc_eq_union
#print axioms B17SlopeTests.filter_exactlyOneCertThrough_Ioc_eq_union_only
#print axioms B17SlopeTests.filter_exactlyOneCertThrough_Ioc_eq_sdiff
#print axioms B17SlopeTests.filter_arm1OnlyCertThrough_Ioc_eq_sdiff
#print axioms B17SlopeTests.filter_arm2OnlyCertThrough_Ioc_eq_sdiff
#print axioms B17SlopeTests.filter_neitherCertThrough_Ioc_eq_sdiff
#print axioms B17SlopeTests.filter_neitherCertThrough_Ioc_eq_inter_sdiff
#print axioms B17SlopeTests.filter_arm1CertThrough_Ioc_eq_union_only_both
#print axioms B17SlopeTests.filter_arm2CertThrough_Ioc_eq_union_only_both
#print axioms B17SlopeTests.filter_eitherCertThrough_Ioc_eq_union_exactlyOne_both
#print axioms B17SlopeTests.Ioc_eq_union_neither_exactlyOne_both
#print axioms B17SlopeTests.disjoint_filter_neither_exactlyOne_Ioc
#print axioms B17SlopeTests.disjoint_filter_neither_both_Ioc
#print axioms B17SlopeTests.disjoint_filter_exactlyOne_both_Ioc
#print axioms B17SlopeTests.disjoint_filter_arm1Only_arm2Only_Ioc
#print axioms B17SlopeTests.disjoint_filter_arm1Only_both_Ioc
#print axioms B17SlopeTests.disjoint_filter_arm2Only_both_Ioc
#print axioms B17SlopeTests.disjoint_filter_neither_either_Ioc
#print axioms B17SlopeTests.filter_both_subset_arm1_Ioc
#print axioms B17SlopeTests.filter_both_subset_arm2_Ioc
#print axioms B17SlopeTests.filter_arm1_subset_either_Ioc
#print axioms B17SlopeTests.filter_arm2_subset_either_Ioc
#print axioms B17SlopeTests.filter_arm1Only_subset_exactlyOne_Ioc
#print axioms B17SlopeTests.filter_arm2Only_subset_exactlyOne_Ioc
#print axioms B17SlopeTests.filter_exactlyOne_subset_either_Ioc
#print axioms B17SlopeTests.filter_neither_subset_Ioc
#print axioms B17SlopeTests.Ioc_eq_union_neither_exactlyOne_both_param
