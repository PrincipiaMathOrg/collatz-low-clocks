import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumAverage

/-!
# B17 slope tests: threshold bounds for weighted phase sums

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices summed an arbitrary
nonnegative weight over each arm phase in a horizon window.
Here, for an arbitrary weight `f : ℕ → ℕ`, a threshold `t`,
and each of the eight phases: the Markov bound
`t * card {phase clocks with t ≤ f L} ≤ phase sum`, the
phase sum splits at the threshold, and a phase sum below a
positive threshold has no clock reaching it.  This is not
another fixed moment: the weight is arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic Markov bound for a weighted phase sum. -/
theorem mul_card_threshold_le_sum_filter_Ioc {p : ℕ → Prop} {J K t : ℕ}
    {f : ℕ → ℕ} :
    t * ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)).card ≤
      ∑ M ∈ (Finset.filter p (Finset.Ioc J K)), f M := by
  have h1 : ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)).card • t ≤
      ∑ M ∈ ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)), f M :=
    Finset.card_nsmul_le_sum _ f t (fun M hM => by
      simp only [Finset.mem_filter] at hM; exact hM.2)
  have h2 : (∑ M ∈ ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)), f M) ≤
      ∑ M ∈ (Finset.filter p (Finset.Ioc J K)), f M :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun M _ _ => Nat.zero_le _)
  have h3 : t * ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)).card =
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)).card • t := by
    rw [smul_eq_mul, mul_comm]
  rw [h3]; exact le_trans h1 h2

/-- Generic: a phase sum splits at a threshold. -/
theorem sum_filter_Ioc_eq_sum_lt_add_sum_ge {p : ℕ → Prop} {J K t : ℕ}
    {f : ℕ → ℕ} :
    (∑ M ∈ (Finset.filter p (Finset.Ioc J K)), f M) =
      (∑ M ∈ ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => f L < t)), f M) +
        ∑ M ∈ ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => t ≤ f L)), f M := by
  have h := Finset.sum_filter_add_sum_filter_not
    (Finset.filter p (Finset.Ioc J K)) (fun L => t ≤ f L) f
  have hnot : (Finset.filter p (Finset.Ioc J K)).filter
        (fun L => ¬ t ≤ f L) =
      (Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L < t) := by
    apply Finset.filter_congr
    intro L _
    simp only [not_le]
  rw [hnot] at h
  rw [add_comm] at h
  exact h.symm

/-- Generic: a phase sum below a positive threshold reaches it nowhere. -/
theorem card_threshold_eq_zero_of_sum_lt_filter_Ioc {p : ℕ → Prop}
    {J K t : ℕ} {f : ℕ → ℕ} (ht : 0 < t)
    (h : (∑ M ∈ (Finset.filter p (Finset.Ioc J K)), f M) < t) :
    ((Finset.filter p (Finset.Ioc J K)).filter
      (fun L => t ≤ f L)).card = 0 := by
  by_contra hne
  have hcard : 1 ≤ ((Finset.filter p (Finset.Ioc J K)).filter
      (fun L => t ≤ f L)).card := Nat.one_le_iff_ne_zero.mpr hne
  have hle := mul_card_threshold_le_sum_filter_Ioc
    (p := p) (J := J) (K := K) (t := t) (f := f)
  have ht2 : t * 1 ≤ t * ((Finset.filter p (Finset.Ioc J K)).filter
      (fun L => t ≤ f L)).card := Nat.mul_le_mul_left t hcard
  omega


/-- mul_card_threshold_le_sum_arm1_Ioc. -/
theorem mul_card_threshold_le_sum_arm1_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) :=
  mul_card_threshold_le_sum_filter_Ioc

/-- sum_arm1_Ioc_eq_sum_lt_add_sum_ge. -/
theorem sum_arm1_Ioc_eq_sum_lt_add_sum_ge {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) = (∑ L ∈ ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)), f L) + (∑ L ∈ ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)), f L) :=
  sum_filter_Ioc_eq_sum_lt_add_sum_ge

/-- card_threshold_eq_zero_of_sum_lt_arm1_Ioc. -/
theorem card_threshold_eq_zero_of_sum_lt_arm1_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} (ht : 0 < t) (h : (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) < t) :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_sum_lt_filter_Ioc ht h


/-- mul_card_threshold_le_sum_arm2_Ioc. -/
theorem mul_card_threshold_le_sum_arm2_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) :=
  mul_card_threshold_le_sum_filter_Ioc

/-- sum_arm2_Ioc_eq_sum_lt_add_sum_ge. -/
theorem sum_arm2_Ioc_eq_sum_lt_add_sum_ge {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) = (∑ L ∈ ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)), f L) + (∑ L ∈ ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)), f L) :=
  sum_filter_Ioc_eq_sum_lt_add_sum_ge

/-- card_threshold_eq_zero_of_sum_lt_arm2_Ioc. -/
theorem card_threshold_eq_zero_of_sum_lt_arm2_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} (ht : 0 < t) (h : (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) < t) :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_sum_lt_filter_Ioc ht h


/-- mul_card_threshold_le_sum_either_Ioc. -/
theorem mul_card_threshold_le_sum_either_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  mul_card_threshold_le_sum_filter_Ioc

/-- sum_either_Ioc_eq_sum_lt_add_sum_ge. -/
theorem sum_either_Ioc_eq_sum_lt_add_sum_ge {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) = (∑ L ∈ ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)), f L) + (∑ L ∈ ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)), f L) :=
  sum_filter_Ioc_eq_sum_lt_add_sum_ge

/-- card_threshold_eq_zero_of_sum_lt_either_Ioc. -/
theorem card_threshold_eq_zero_of_sum_lt_either_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} (ht : 0 < t) (h : (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) < t) :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_sum_lt_filter_Ioc ht h


/-- mul_card_threshold_le_sum_both_Ioc. -/
theorem mul_card_threshold_le_sum_both_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) :=
  mul_card_threshold_le_sum_filter_Ioc

/-- sum_both_Ioc_eq_sum_lt_add_sum_ge. -/
theorem sum_both_Ioc_eq_sum_lt_add_sum_ge {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) = (∑ L ∈ ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)), f L) + (∑ L ∈ ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)), f L) :=
  sum_filter_Ioc_eq_sum_lt_add_sum_ge

/-- card_threshold_eq_zero_of_sum_lt_both_Ioc. -/
theorem card_threshold_eq_zero_of_sum_lt_both_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} (ht : 0 < t) (h : (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) < t) :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_sum_lt_filter_Ioc ht h


/-- mul_card_threshold_le_sum_neither_Ioc. -/
theorem mul_card_threshold_le_sum_neither_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  mul_card_threshold_le_sum_filter_Ioc

/-- sum_neither_Ioc_eq_sum_lt_add_sum_ge. -/
theorem sum_neither_Ioc_eq_sum_lt_add_sum_ge {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) = (∑ L ∈ ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)), f L) + (∑ L ∈ ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)), f L) :=
  sum_filter_Ioc_eq_sum_lt_add_sum_ge

/-- card_threshold_eq_zero_of_sum_lt_neither_Ioc. -/
theorem card_threshold_eq_zero_of_sum_lt_neither_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} (ht : 0 < t) (h : (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) < t) :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_sum_lt_filter_Ioc ht h


/-- mul_card_threshold_le_sum_exactlyOne_Ioc. -/
theorem mul_card_threshold_le_sum_exactlyOne_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) :=
  mul_card_threshold_le_sum_filter_Ioc

/-- sum_exactlyOne_Ioc_eq_sum_lt_add_sum_ge. -/
theorem sum_exactlyOne_Ioc_eq_sum_lt_add_sum_ge {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) = (∑ L ∈ ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)), f L) + (∑ L ∈ ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)), f L) :=
  sum_filter_Ioc_eq_sum_lt_add_sum_ge

/-- card_threshold_eq_zero_of_sum_lt_exactlyOne_Ioc. -/
theorem card_threshold_eq_zero_of_sum_lt_exactlyOne_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} (ht : 0 < t) (h : (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) < t) :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_sum_lt_filter_Ioc ht h


/-- mul_card_threshold_le_sum_arm1Only_Ioc. -/
theorem mul_card_threshold_le_sum_arm1Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  mul_card_threshold_le_sum_filter_Ioc

/-- sum_arm1Only_Ioc_eq_sum_lt_add_sum_ge. -/
theorem sum_arm1Only_Ioc_eq_sum_lt_add_sum_ge {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) = (∑ L ∈ ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)), f L) + (∑ L ∈ ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)), f L) :=
  sum_filter_Ioc_eq_sum_lt_add_sum_ge

/-- card_threshold_eq_zero_of_sum_lt_arm1Only_Ioc. -/
theorem card_threshold_eq_zero_of_sum_lt_arm1Only_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} (ht : 0 < t) (h : (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) < t) :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_sum_lt_filter_Ioc ht h


/-- mul_card_threshold_le_sum_arm2Only_Ioc. -/
theorem mul_card_threshold_le_sum_arm2Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  mul_card_threshold_le_sum_filter_Ioc

/-- sum_arm2Only_Ioc_eq_sum_lt_add_sum_ge. -/
theorem sum_arm2Only_Ioc_eq_sum_lt_add_sum_ge {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) = (∑ L ∈ ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)), f L) + (∑ L ∈ ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)), f L) :=
  sum_filter_Ioc_eq_sum_lt_add_sum_ge

/-- card_threshold_eq_zero_of_sum_lt_arm2Only_Ioc. -/
theorem card_threshold_eq_zero_of_sum_lt_arm2Only_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} (ht : 0 < t) (h : (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) < t) :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_sum_lt_filter_Ioc ht h


end B17SlopeTests
