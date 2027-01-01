import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumDistribution

/-!
# B17 slope tests: cumulative counts for weighted phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution
function of an arbitrary nonnegative weight over each arm phase
in a horizon window from its exact levels.  Here are the
cumulative identities: below-threshold plus threshold counts
exhaust the phase, at-or-below plus next-threshold counts
exhaust it, the below / at-or-below counts are monotone in
the threshold, and an exact level count is bounded by both
the threshold count and the at-or-below count at that level.
This is not another fixed moment: the weight is arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: below-threshold and threshold counts exhaust
the phase. -/
theorem card_lt_add_card_threshold_eq_card_filter_Ioc {p : ℕ → Prop}
    {J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L < t)).card +
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)).card =
      (Finset.filter p (Finset.Ioc J K)).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.filter p (Finset.Ioc J K))
    (p := fun L => f L < t)
  rw [← h]
  congr 1
  congr 1
  ext L
  simp only [Finset.mem_filter, not_lt]

/-- Generic: at-or-below and next-threshold counts exhaust
the phase. -/
theorem card_le_add_card_threshold_succ_eq_card_filter_Ioc
    {p : ℕ → Prop} {J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L ≤ t)).card +
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t + 1 ≤ f L)).card =
      (Finset.filter p (Finset.Ioc J K)).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.filter p (Finset.Ioc J K))
    (p := fun L => f L ≤ t)
  rw [← h]
  congr 1
  congr 1
  ext L
  simp only [Finset.mem_filter, not_le]
  constructor
  · rintro ⟨hL, h⟩
    exact ⟨hL, h⟩
  · rintro ⟨hL, h⟩
    exact ⟨hL, by omega⟩

/-- Generic: the below-threshold count is monotone in the
threshold. -/
theorem card_lt_mono_filter_Ioc {p : ℕ → Prop}
    {J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L < s)).card ≤
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L < t)).card := by
  apply Finset.card_le_card
  intro L hL
  simp only [Finset.mem_filter] at hL ⊢
  exact ⟨hL.1, by omega⟩

/-- Generic: the at-or-below count is monotone in the
threshold. -/
theorem card_le_mono_filter_Ioc {p : ℕ → Prop}
    {J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L ≤ s)).card ≤
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L ≤ t)).card := by
  apply Finset.card_le_card
  intro L hL
  simp only [Finset.mem_filter] at hL ⊢
  exact ⟨hL.1, by omega⟩

/-- Generic: an exact level count is at most the threshold
count at that level. -/
theorem card_eq_le_card_threshold_filter_Ioc {p : ℕ → Prop}
    {J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L = t)).card ≤
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)).card := by
  apply Finset.card_le_card
  intro L hL
  simp only [Finset.mem_filter] at hL ⊢
  exact ⟨hL.1, by omega⟩

/-- Generic: an exact level count is at most the
at-or-below count at that level. -/
theorem card_eq_le_card_le_filter_Ioc {p : ℕ → Prop}
    {J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L = t)).card ≤
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L ≤ t)).card := by
  apply Finset.card_le_card
  intro L hL
  simp only [Finset.mem_filter] at hL ⊢
  exact ⟨hL.1, by omega⟩


/-- card_lt_add_card_threshold_arm1_Ioc. -/
theorem card_lt_add_card_threshold_arm1_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card + ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  card_lt_add_card_threshold_eq_card_filter_Ioc

/-- card_le_add_card_threshold_succ_arm1_Ioc. -/
theorem card_le_add_card_threshold_succ_arm1_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card + ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  card_le_add_card_threshold_succ_eq_card_filter_Ioc

/-- card_lt_mono_arm1_Ioc. -/
theorem card_lt_mono_arm1_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < s)).card ≤ ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card :=
  card_lt_mono_filter_Ioc h

/-- card_le_mono_arm1_Ioc. -/
theorem card_le_mono_arm1_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ s)).card ≤ ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_le_mono_filter_Ioc h

/-- card_eq_le_card_threshold_arm1_Ioc. -/
theorem card_eq_le_card_threshold_arm1_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_eq_le_card_threshold_filter_Ioc

/-- card_eq_le_card_le_arm1_Ioc. -/
theorem card_eq_le_card_le_arm1_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_eq_le_card_le_filter_Ioc

/-- card_lt_add_card_threshold_arm2_Ioc. -/
theorem card_lt_add_card_threshold_arm2_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card + ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  card_lt_add_card_threshold_eq_card_filter_Ioc

/-- card_le_add_card_threshold_succ_arm2_Ioc. -/
theorem card_le_add_card_threshold_succ_arm2_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card + ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  card_le_add_card_threshold_succ_eq_card_filter_Ioc

/-- card_lt_mono_arm2_Ioc. -/
theorem card_lt_mono_arm2_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < s)).card ≤ ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card :=
  card_lt_mono_filter_Ioc h

/-- card_le_mono_arm2_Ioc. -/
theorem card_le_mono_arm2_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ s)).card ≤ ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_le_mono_filter_Ioc h

/-- card_eq_le_card_threshold_arm2_Ioc. -/
theorem card_eq_le_card_threshold_arm2_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_eq_le_card_threshold_filter_Ioc

/-- card_eq_le_card_le_arm2_Ioc. -/
theorem card_eq_le_card_le_arm2_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_eq_le_card_le_filter_Ioc

/-- card_lt_add_card_threshold_either_Ioc. -/
theorem card_lt_add_card_threshold_either_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card + ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  card_lt_add_card_threshold_eq_card_filter_Ioc

/-- card_le_add_card_threshold_succ_either_Ioc. -/
theorem card_le_add_card_threshold_succ_either_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card + ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  card_le_add_card_threshold_succ_eq_card_filter_Ioc

/-- card_lt_mono_either_Ioc. -/
theorem card_lt_mono_either_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < s)).card ≤ ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card :=
  card_lt_mono_filter_Ioc h

/-- card_le_mono_either_Ioc. -/
theorem card_le_mono_either_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ s)).card ≤ ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_le_mono_filter_Ioc h

/-- card_eq_le_card_threshold_either_Ioc. -/
theorem card_eq_le_card_threshold_either_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_eq_le_card_threshold_filter_Ioc

/-- card_eq_le_card_le_either_Ioc. -/
theorem card_eq_le_card_le_either_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_eq_le_card_le_filter_Ioc

/-- card_lt_add_card_threshold_both_Ioc. -/
theorem card_lt_add_card_threshold_both_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card + ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  card_lt_add_card_threshold_eq_card_filter_Ioc

/-- card_le_add_card_threshold_succ_both_Ioc. -/
theorem card_le_add_card_threshold_succ_both_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card + ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  card_le_add_card_threshold_succ_eq_card_filter_Ioc

/-- card_lt_mono_both_Ioc. -/
theorem card_lt_mono_both_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < s)).card ≤ ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card :=
  card_lt_mono_filter_Ioc h

/-- card_le_mono_both_Ioc. -/
theorem card_le_mono_both_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ s)).card ≤ ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_le_mono_filter_Ioc h

/-- card_eq_le_card_threshold_both_Ioc. -/
theorem card_eq_le_card_threshold_both_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_eq_le_card_threshold_filter_Ioc

/-- card_eq_le_card_le_both_Ioc. -/
theorem card_eq_le_card_le_both_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_eq_le_card_le_filter_Ioc

/-- card_lt_add_card_threshold_neither_Ioc. -/
theorem card_lt_add_card_threshold_neither_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card + ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  card_lt_add_card_threshold_eq_card_filter_Ioc

/-- card_le_add_card_threshold_succ_neither_Ioc. -/
theorem card_le_add_card_threshold_succ_neither_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card + ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  card_le_add_card_threshold_succ_eq_card_filter_Ioc

/-- card_lt_mono_neither_Ioc. -/
theorem card_lt_mono_neither_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < s)).card ≤ ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card :=
  card_lt_mono_filter_Ioc h

/-- card_le_mono_neither_Ioc. -/
theorem card_le_mono_neither_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ s)).card ≤ ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_le_mono_filter_Ioc h

/-- card_eq_le_card_threshold_neither_Ioc. -/
theorem card_eq_le_card_threshold_neither_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_eq_le_card_threshold_filter_Ioc

/-- card_eq_le_card_le_neither_Ioc. -/
theorem card_eq_le_card_le_neither_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_eq_le_card_le_filter_Ioc

/-- card_lt_add_card_threshold_exactlyOne_Ioc. -/
theorem card_lt_add_card_threshold_exactlyOne_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card + ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  card_lt_add_card_threshold_eq_card_filter_Ioc

/-- card_le_add_card_threshold_succ_exactlyOne_Ioc. -/
theorem card_le_add_card_threshold_succ_exactlyOne_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card + ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  card_le_add_card_threshold_succ_eq_card_filter_Ioc

/-- card_lt_mono_exactlyOne_Ioc. -/
theorem card_lt_mono_exactlyOne_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < s)).card ≤ ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card :=
  card_lt_mono_filter_Ioc h

/-- card_le_mono_exactlyOne_Ioc. -/
theorem card_le_mono_exactlyOne_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ s)).card ≤ ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_le_mono_filter_Ioc h

/-- card_eq_le_card_threshold_exactlyOne_Ioc. -/
theorem card_eq_le_card_threshold_exactlyOne_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_eq_le_card_threshold_filter_Ioc

/-- card_eq_le_card_le_exactlyOne_Ioc. -/
theorem card_eq_le_card_le_exactlyOne_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_eq_le_card_le_filter_Ioc

/-- card_lt_add_card_threshold_arm1Only_Ioc. -/
theorem card_lt_add_card_threshold_arm1Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card + ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  card_lt_add_card_threshold_eq_card_filter_Ioc

/-- card_le_add_card_threshold_succ_arm1Only_Ioc. -/
theorem card_le_add_card_threshold_succ_arm1Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card + ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  card_le_add_card_threshold_succ_eq_card_filter_Ioc

/-- card_lt_mono_arm1Only_Ioc. -/
theorem card_lt_mono_arm1Only_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < s)).card ≤ ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card :=
  card_lt_mono_filter_Ioc h

/-- card_le_mono_arm1Only_Ioc. -/
theorem card_le_mono_arm1Only_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ s)).card ≤ ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_le_mono_filter_Ioc h

/-- card_eq_le_card_threshold_arm1Only_Ioc. -/
theorem card_eq_le_card_threshold_arm1Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_eq_le_card_threshold_filter_Ioc

/-- card_eq_le_card_le_arm1Only_Ioc. -/
theorem card_eq_le_card_le_arm1Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_eq_le_card_le_filter_Ioc

/-- card_lt_add_card_threshold_arm2Only_Ioc. -/
theorem card_lt_add_card_threshold_arm2Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card + ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  card_lt_add_card_threshold_eq_card_filter_Ioc

/-- card_le_add_card_threshold_succ_arm2Only_Ioc. -/
theorem card_le_add_card_threshold_succ_arm2Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card + ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  card_le_add_card_threshold_succ_eq_card_filter_Ioc

/-- card_lt_mono_arm2Only_Ioc. -/
theorem card_lt_mono_arm2Only_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < s)).card ≤ ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card :=
  card_lt_mono_filter_Ioc h

/-- card_le_mono_arm2Only_Ioc. -/
theorem card_le_mono_arm2Only_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ s)).card ≤ ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_le_mono_filter_Ioc h

/-- card_eq_le_card_threshold_arm2Only_Ioc. -/
theorem card_eq_le_card_threshold_arm2Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_eq_le_card_threshold_filter_Ioc

/-- card_eq_le_card_le_arm2Only_Ioc. -/
theorem card_eq_le_card_le_arm2Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card ≤ ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card :=
  card_eq_le_card_le_filter_Ioc

#print axioms card_lt_add_card_threshold_eq_card_filter_Ioc
#print axioms card_le_add_card_threshold_succ_eq_card_filter_Ioc
#print axioms card_lt_mono_filter_Ioc
#print axioms card_le_mono_filter_Ioc
#print axioms card_eq_le_card_threshold_filter_Ioc
#print axioms card_eq_le_card_le_filter_Ioc
#print axioms card_lt_add_card_threshold_both_Ioc

end B17SlopeTests
