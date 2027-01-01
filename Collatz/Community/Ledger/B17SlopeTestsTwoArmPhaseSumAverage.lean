import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumMaxMin

/-!
# B17 slope tests: average/extremal clocks for weighted phase sums

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices summed an arbitrary
nonnegative weight over each arm phase in a horizon window.
Here, for an arbitrary weight `f : ℕ → ℕ` and each of the
eight phases, a nonempty phase contains a clock whose weight
is at least the phase average (`sum ≤ card * f L`) and a clock
whose weight is at most the phase average (`card * f L ≤ sum`);
also one phase clock's weight is at most the phase sum.
This is not another fixed moment: the weight is
arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: a nonempty phase has a clock at least the average. -/
theorem exists_sum_filter_Ioc_le_card_mul {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter p (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ Finset.filter p (Finset.Ioc J K),
      (∑ M ∈ (Finset.filter p (Finset.Ioc J K)), f M) ≤
        (Finset.filter p (Finset.Ioc J K)).card * f L := by
  obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image _ f h
  refine ⟨L, hL, ?_⟩
  have := Finset.sum_le_card_nsmul (Finset.filter p (Finset.Ioc J K)) f (f L) hmax
  simpa using this

/-- Generic: a nonempty phase has a clock at most the average. -/
theorem exists_card_mul_le_sum_filter_Ioc {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter p (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ Finset.filter p (Finset.Ioc J K),
      (Finset.filter p (Finset.Ioc J K)).card * f L ≤
        ∑ M ∈ (Finset.filter p (Finset.Ioc J K)), f M := by
  obtain ⟨L, hL, hmin⟩ := Finset.exists_min_image _ f h
  refine ⟨L, hL, ?_⟩
  have := Finset.card_nsmul_le_sum (Finset.filter p (Finset.Ioc J K)) f (f L) hmin
  simpa using this

/-- Generic: one phase clock weight is at most the phase sum. -/
theorem single_le_sum_filter_Ioc {p : ℕ → Prop} {J K L : ℕ} {f : ℕ → ℕ}
    (hL : L ∈ Finset.filter p (Finset.Ioc J K)) :
    f L ≤ ∑ M ∈ (Finset.filter p (Finset.Ioc J K)), f M :=
  Finset.single_le_sum (fun M _ => Nat.zero_le _) hL


/-- exists_sum_arm1_Ioc_le_card_mul. -/
theorem exists_sum_arm1_Ioc_le_card_mul {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * f L :=
  exists_sum_filter_Ioc_le_card_mul h

/-- exists_card_mul_le_sum_arm1_Ioc. -/
theorem exists_card_mul_le_sum_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * f L ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) :=
  exists_card_mul_le_sum_filter_Ioc h

/-- single_le_sum_arm1_Ioc. -/
theorem single_le_sum_arm1_Ioc {r J K L : ℕ} {f : ℕ → ℕ}
    (hL : L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K))) :
    f L ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) :=
  single_le_sum_filter_Ioc hL


/-- exists_sum_arm2_Ioc_le_card_mul. -/
theorem exists_sum_arm2_Ioc_le_card_mul {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * f L :=
  exists_sum_filter_Ioc_le_card_mul h

/-- exists_card_mul_le_sum_arm2_Ioc. -/
theorem exists_card_mul_le_sum_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * f L ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) :=
  exists_card_mul_le_sum_filter_Ioc h

/-- single_le_sum_arm2_Ioc. -/
theorem single_le_sum_arm2_Ioc {r J K L : ℕ} {f : ℕ → ℕ}
    (hL : L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K))) :
    f L ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) :=
  single_le_sum_filter_Ioc hL


/-- exists_sum_either_Ioc_le_card_mul. -/
theorem exists_sum_either_Ioc_le_card_mul {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * f L :=
  exists_sum_filter_Ioc_le_card_mul h

/-- exists_card_mul_le_sum_either_Ioc. -/
theorem exists_card_mul_le_sum_either_Ioc {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * f L ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  exists_card_mul_le_sum_filter_Ioc h

/-- single_le_sum_either_Ioc. -/
theorem single_le_sum_either_Ioc {r J K L : ℕ} {f : ℕ → ℕ}
    (hL : L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K))) :
    f L ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  single_le_sum_filter_Ioc hL


/-- exists_sum_both_Ioc_le_card_mul. -/
theorem exists_sum_both_Ioc_le_card_mul {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * f L :=
  exists_sum_filter_Ioc_le_card_mul h

/-- exists_card_mul_le_sum_both_Ioc. -/
theorem exists_card_mul_le_sum_both_Ioc {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * f L ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) :=
  exists_card_mul_le_sum_filter_Ioc h

/-- single_le_sum_both_Ioc. -/
theorem single_le_sum_both_Ioc {r J K L : ℕ} {f : ℕ → ℕ}
    (hL : L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K))) :
    f L ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) :=
  single_le_sum_filter_Ioc hL


/-- exists_sum_neither_Ioc_le_card_mul. -/
theorem exists_sum_neither_Ioc_le_card_mul {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * f L :=
  exists_sum_filter_Ioc_le_card_mul h

/-- exists_card_mul_le_sum_neither_Ioc. -/
theorem exists_card_mul_le_sum_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * f L ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  exists_card_mul_le_sum_filter_Ioc h

/-- single_le_sum_neither_Ioc. -/
theorem single_le_sum_neither_Ioc {r J K L : ℕ} {f : ℕ → ℕ}
    (hL : L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K))) :
    f L ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  single_le_sum_filter_Ioc hL


/-- exists_sum_exactlyOne_Ioc_le_card_mul. -/
theorem exists_sum_exactlyOne_Ioc_le_card_mul {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * f L :=
  exists_sum_filter_Ioc_le_card_mul h

/-- exists_card_mul_le_sum_exactlyOne_Ioc. -/
theorem exists_card_mul_le_sum_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * f L ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) :=
  exists_card_mul_le_sum_filter_Ioc h

/-- single_le_sum_exactlyOne_Ioc. -/
theorem single_le_sum_exactlyOne_Ioc {r J K L : ℕ} {f : ℕ → ℕ}
    (hL : L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K))) :
    f L ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) :=
  single_le_sum_filter_Ioc hL


/-- exists_sum_arm1Only_Ioc_le_card_mul. -/
theorem exists_sum_arm1Only_Ioc_le_card_mul {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * f L :=
  exists_sum_filter_Ioc_le_card_mul h

/-- exists_card_mul_le_sum_arm1Only_Ioc. -/
theorem exists_card_mul_le_sum_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * f L ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  exists_card_mul_le_sum_filter_Ioc h

/-- single_le_sum_arm1Only_Ioc. -/
theorem single_le_sum_arm1Only_Ioc {r J K L : ℕ} {f : ℕ → ℕ}
    (hL : L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K))) :
    f L ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  single_le_sum_filter_Ioc hL


/-- exists_sum_arm2Only_Ioc_le_card_mul. -/
theorem exists_sum_arm2Only_Ioc_le_card_mul {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * f L :=
  exists_sum_filter_Ioc_le_card_mul h

/-- exists_card_mul_le_sum_arm2Only_Ioc. -/
theorem exists_card_mul_le_sum_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    ∃ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * f L ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  exists_card_mul_le_sum_filter_Ioc h

/-- single_le_sum_arm2Only_Ioc. -/
theorem single_le_sum_arm2Only_Ioc {r J K L : ℕ} {f : ℕ → ℕ}
    (hL : L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K))) :
    f L ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  single_le_sum_filter_Ioc hL


end B17SlopeTests
