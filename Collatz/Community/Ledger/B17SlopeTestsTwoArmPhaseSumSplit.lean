import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSums

/-!
# B17 slope tests: weighted phase sums split and grow with the window

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice summed an arbitrary
nonnegative weight `f : ℕ → ℕ` over each arm phase in a horizon
window.  Here each of the eight phase sums splits at any
intermediate clock `J ≤ M ≤ K`, is monotone when the window
widens on either side, and vanishes exactly when `f` vanishes
on that phase inside the window (equivalently, is positive
exactly when some phase clock in the window carries positive
weight).  This is not another fixed moment: `f` is arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic phase-sum split at an intermediate clock. -/
theorem sum_filter_Ioc_split {p : ℕ → Prop} {J M K : ℕ} {f : ℕ → ℕ}
    (hJM : J ≤ M) (hMK : M ≤ K) :
    ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J M)), f L) +
      ∑ L ∈ (Finset.filter p (Finset.Ioc M K)), f L := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ hJM hMK]

/-- Generic phase-sum monotonicity under window widening. -/
theorem sum_filter_Ioc_mono {p : ℕ → Prop} {J J' K K' : ℕ} {f : ℕ → ℕ}
    (hJ : J' ≤ J) (hK : K ≤ K') :
    ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J' K')), f L := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_Ioc.mpr
      ⟨lt_of_le_of_lt hJ (Finset.mem_Ioc.mp hx.1).1,
       le_trans (Finset.mem_Ioc.mp hx.1).2 hK⟩, hx.2⟩
  · intro x _ _; exact Nat.zero_le _

/-- Generic phase-sum vanishing criterion. -/
theorem sum_filter_Ioc_eq_zero_iff {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) = 0 ↔
      ∀ L ∈ Finset.Ioc J K, p L → f L = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Nat.zero_le _)]
  constructor
  · intro h L hL hp
    exact h L (Finset.mem_filter.mpr ⟨hL, hp⟩)
  · intro h L hL
    exact h L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2

/-- Generic phase-sum positivity criterion. -/
theorem sum_filter_Ioc_pos_iff {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    0 < (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) ↔
      ∃ L ∈ Finset.Ioc J K, p L ∧ 0 < f L := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hz : (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) = 0 :=
      sum_filter_Ioc_eq_zero_iff.mpr
        (fun L hL hp => Nat.le_zero.mp (hcon L hL hp))
    omega
  · rintro ⟨L, hL, hp, hf⟩
    exact lt_of_lt_of_le hf
      (Finset.single_le_sum (fun x _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hL, hp⟩))


/-- sum_arm1_Ioc_split. -/
theorem sum_arm1_Ioc_split {r J M K : ℕ} {f : ℕ → ℕ}
    (hJM : J ≤ M) (hMK : M ≤ K) :
    ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L =
      (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J M)), f L) +
      ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc M K)), f L :=
  sum_filter_Ioc_split hJM hMK

/-- sum_arm1_Ioc_mono. -/
theorem sum_arm1_Ioc_mono {r J J' K K' : ℕ} {f : ℕ → ℕ}
    (hJ : J' ≤ J) (hK : K ≤ K') :
    ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤
      ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J' K')), f L :=
  sum_filter_Ioc_mono hJ hK


/-- sum_arm2_Ioc_split. -/
theorem sum_arm2_Ioc_split {r J M K : ℕ} {f : ℕ → ℕ}
    (hJM : J ≤ M) (hMK : M ≤ K) :
    ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L =
      (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J M)), f L) +
      ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc M K)), f L :=
  sum_filter_Ioc_split hJM hMK

/-- sum_arm2_Ioc_mono. -/
theorem sum_arm2_Ioc_mono {r J J' K K' : ℕ} {f : ℕ → ℕ}
    (hJ : J' ≤ J) (hK : K ≤ K') :
    ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤
      ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J' K')), f L :=
  sum_filter_Ioc_mono hJ hK


/-- sum_either_Ioc_split. -/
theorem sum_either_Ioc_split {r J M K : ℕ} {f : ℕ → ℕ}
    (hJM : J ≤ M) (hMK : M ≤ K) :
    ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L =
      (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J M)), f L) +
      ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc M K)), f L :=
  sum_filter_Ioc_split hJM hMK

/-- sum_either_Ioc_mono. -/
theorem sum_either_Ioc_mono {r J J' K K' : ℕ} {f : ℕ → ℕ}
    (hJ : J' ≤ J) (hK : K ≤ K') :
    ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤
      ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J' K')), f L :=
  sum_filter_Ioc_mono hJ hK


/-- sum_both_Ioc_split. -/
theorem sum_both_Ioc_split {r J M K : ℕ} {f : ℕ → ℕ}
    (hJM : J ≤ M) (hMK : M ≤ K) :
    ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L =
      (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J M)), f L) +
      ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc M K)), f L :=
  sum_filter_Ioc_split hJM hMK

/-- sum_both_Ioc_mono. -/
theorem sum_both_Ioc_mono {r J J' K K' : ℕ} {f : ℕ → ℕ}
    (hJ : J' ≤ J) (hK : K ≤ K') :
    ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤
      ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J' K')), f L :=
  sum_filter_Ioc_mono hJ hK


/-- sum_neither_Ioc_split. -/
theorem sum_neither_Ioc_split {r J M K : ℕ} {f : ℕ → ℕ}
    (hJM : J ≤ M) (hMK : M ≤ K) :
    ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L =
      (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J M)), f L) +
      ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc M K)), f L :=
  sum_filter_Ioc_split hJM hMK

/-- sum_neither_Ioc_mono. -/
theorem sum_neither_Ioc_mono {r J J' K K' : ℕ} {f : ℕ → ℕ}
    (hJ : J' ≤ J) (hK : K ≤ K') :
    ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤
      ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J' K')), f L :=
  sum_filter_Ioc_mono hJ hK


/-- sum_exactlyOne_Ioc_split. -/
theorem sum_exactlyOne_Ioc_split {r J M K : ℕ} {f : ℕ → ℕ}
    (hJM : J ≤ M) (hMK : M ≤ K) :
    ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L =
      (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J M)), f L) +
      ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc M K)), f L :=
  sum_filter_Ioc_split hJM hMK

/-- sum_exactlyOne_Ioc_mono. -/
theorem sum_exactlyOne_Ioc_mono {r J J' K K' : ℕ} {f : ℕ → ℕ}
    (hJ : J' ≤ J) (hK : K ≤ K') :
    ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤
      ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J' K')), f L :=
  sum_filter_Ioc_mono hJ hK


/-- sum_arm1Only_Ioc_split. -/
theorem sum_arm1Only_Ioc_split {r J M K : ℕ} {f : ℕ → ℕ}
    (hJM : J ≤ M) (hMK : M ≤ K) :
    ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L =
      (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J M)), f L) +
      ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc M K)), f L :=
  sum_filter_Ioc_split hJM hMK

/-- sum_arm1Only_Ioc_mono. -/
theorem sum_arm1Only_Ioc_mono {r J J' K K' : ℕ} {f : ℕ → ℕ}
    (hJ : J' ≤ J) (hK : K ≤ K') :
    ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤
      ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J' K')), f L :=
  sum_filter_Ioc_mono hJ hK


/-- sum_arm2Only_Ioc_split. -/
theorem sum_arm2Only_Ioc_split {r J M K : ℕ} {f : ℕ → ℕ}
    (hJM : J ≤ M) (hMK : M ≤ K) :
    ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L =
      (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J M)), f L) +
      ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc M K)), f L :=
  sum_filter_Ioc_split hJM hMK

/-- sum_arm2Only_Ioc_mono. -/
theorem sum_arm2Only_Ioc_mono {r J J' K K' : ℕ} {f : ℕ → ℕ}
    (hJ : J' ≤ J) (hK : K ≤ K') :
    ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤
      ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J' K')), f L :=
  sum_filter_Ioc_mono hJ hK


/-- sum_both_Ioc_eq_zero_iff. -/
theorem sum_both_Ioc_eq_zero_iff {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) = 0 ↔
      ∀ L ∈ Finset.Ioc J K, BothCertThrough r L → f L = 0 :=
  sum_filter_Ioc_eq_zero_iff

/-- sum_either_Ioc_pos_iff. -/
theorem sum_either_Ioc_pos_iff {r J K : ℕ} {f : ℕ → ℕ} :
    0 < (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) ↔
      ∃ L ∈ Finset.Ioc J K, EitherCertThrough r L ∧ 0 < f L :=
  sum_filter_Ioc_pos_iff

/-- Concrete-parameter both-phase weighted-sum split. -/
theorem sum_both_Ioc_split_param
    {low t J M K : ℕ} {f : ℕ → ℕ} (hJM : J ≤ M) (hMK : M ≤ K) :
    (∑ L ∈ Finset.filter
        (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
          (Finset.Ioc J K), f L) =
      (∑ L ∈ Finset.filter
          (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J M), f L) +
      ∑ L ∈ Finset.filter
          (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc M K), f L :=
  sum_both_Ioc_split hJM hMK

end B17SlopeTests

#print axioms B17SlopeTests.sum_filter_Ioc_split
#print axioms B17SlopeTests.sum_filter_Ioc_mono
#print axioms B17SlopeTests.sum_filter_Ioc_eq_zero_iff
#print axioms B17SlopeTests.sum_filter_Ioc_pos_iff
#print axioms B17SlopeTests.sum_arm1_Ioc_split
#print axioms B17SlopeTests.sum_arm1_Ioc_mono
#print axioms B17SlopeTests.sum_arm2_Ioc_split
#print axioms B17SlopeTests.sum_arm2_Ioc_mono
#print axioms B17SlopeTests.sum_either_Ioc_split
#print axioms B17SlopeTests.sum_either_Ioc_mono
#print axioms B17SlopeTests.sum_both_Ioc_split
#print axioms B17SlopeTests.sum_both_Ioc_mono
#print axioms B17SlopeTests.sum_neither_Ioc_split
#print axioms B17SlopeTests.sum_neither_Ioc_mono
#print axioms B17SlopeTests.sum_exactlyOne_Ioc_split
#print axioms B17SlopeTests.sum_exactlyOne_Ioc_mono
#print axioms B17SlopeTests.sum_arm1Only_Ioc_split
#print axioms B17SlopeTests.sum_arm1Only_Ioc_mono
#print axioms B17SlopeTests.sum_arm2Only_Ioc_split
#print axioms B17SlopeTests.sum_arm2Only_Ioc_mono
#print axioms B17SlopeTests.sum_both_Ioc_eq_zero_iff
#print axioms B17SlopeTests.sum_either_Ioc_pos_iff
#print axioms B17SlopeTests.sum_both_Ioc_split_param
