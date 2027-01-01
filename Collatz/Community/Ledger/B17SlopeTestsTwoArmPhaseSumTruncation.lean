import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumCumulative

/-!
# B17 slope tests: truncated weights over arm phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the cumulative
distribution of an arbitrary nonnegative weight over each arm
phase in a horizon window.  Here is the truncation at a
threshold `t`: the truncated sum `∑ min (f L) t` is the
layer-cake sum of the threshold counts up to `t`, the excess
sum `∑ (f L - t)` plus the truncated sum is the full sum,
the truncated sum is at most `card * t` and at least
`t` times the threshold count, the excess sum vanishes iff
the weight is at most `t` throughout the phase, and the
truncated sum is monotone in the threshold.  This is not
another fixed moment: the weight is arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: the truncated sum is the layer-cake sum of the
threshold counts up to the threshold. -/
theorem sum_min_weight_eq_sum_card_threshold_filter_Ioc
    {p : ℕ → Prop} {J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) t) =
      ∑ s ∈ Finset.Icc 1 t,
        ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => s ≤ f L)).card := by
  have h := sum_filter_Ioc_eq_sum_card_threshold
    (p := p) (J := J) (K := K) (M := t)
    (f := fun L => min (f L) t)
    (fun L _ => min_le_right _ _)
  rw [h]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_Icc] at hs
  congr 1
  apply Finset.filter_congr
  intro L _
  constructor <;> intro hL <;> omega

/-- Generic: excess sum plus truncated sum is the full
sum. -/
theorem sum_sub_threshold_add_sum_min_weight_filter_Ioc
    {p : ℕ → Prop} {J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L - t)) +
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (f L) t) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  omega

/-- Generic: the truncated sum is at most the phase
cardinality times the threshold. -/
theorem sum_min_weight_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) t) ≤
      (Finset.filter p (Finset.Ioc J K)).card * t := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) t)
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), t :=
        Finset.sum_le_sum (fun L _ => min_le_right _ _)
    _ = (Finset.filter p (Finset.Ioc J K)).card * t := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: the threshold times the threshold count is at
most the truncated sum. -/
theorem mul_card_threshold_le_sum_min_weight_filter_Ioc
    {p : ℕ → Prop} {J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) t := by
  calc t * ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => t ≤ f L)).card
      = ∑ L ∈ ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => t ≤ f L)), t := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ L ∈ ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => t ≤ f L)), min (f L) t := by
        apply Finset.sum_le_sum
        intro L hL
        simp only [Finset.mem_filter] at hL
        omega
    _ ≤ ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          min (f L) t :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _)
          (fun L _ _ => Nat.zero_le _)

/-- Generic: the excess sum vanishes iff the weight is at
most the threshold throughout the phase. -/
theorem sum_sub_threshold_eq_zero_iff_filter_Ioc
    {p : ℕ → Prop} {J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L - t)) = 0 ↔
      ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ t := by
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun L _ => Nat.zero_le _)]
  constructor
  · intro h L hL
    have := h L hL
    omega
  · intro h L hL
    have := h L hL
    omega

/-- Generic: the truncated sum is monotone in the
threshold. -/
theorem sum_min_weight_mono_threshold_filter_Ioc
    {p : ℕ → Prop} {J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) s) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) t :=
  Finset.sum_le_sum (fun L _ => by omega)


/-- sum_min_weight_eq_sum_card_threshold_arm1_Ioc. -/
theorem sum_min_weight_eq_sum_card_threshold_arm1_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ s ∈ Finset.Icc 1 t, ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_min_weight_eq_sum_card_threshold_filter_Ioc

/-- sum_sub_threshold_add_sum_min_weight_arm1_Ioc. -/
theorem sum_sub_threshold_add_sum_min_weight_arm1_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L - t)) + (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sub_threshold_add_sum_min_weight_filter_Ioc

/-- sum_min_weight_le_card_mul_arm1_Ioc. -/
theorem sum_min_weight_le_card_mul_arm1_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) t) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * t :=
  sum_min_weight_le_card_mul_filter_Ioc

/-- mul_card_threshold_le_sum_min_weight_arm1_Ioc. -/
theorem mul_card_threshold_le_sum_min_weight_arm1_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  mul_card_threshold_le_sum_min_weight_filter_Ioc

/-- sum_sub_threshold_eq_zero_iff_arm1_Ioc. -/
theorem sum_sub_threshold_eq_zero_iff_arm1_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L - t)) = 0 ↔ ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ t :=
  sum_sub_threshold_eq_zero_iff_filter_Ioc

/-- sum_min_weight_mono_threshold_arm1_Ioc. -/
theorem sum_min_weight_mono_threshold_arm1_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) s) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  sum_min_weight_mono_threshold_filter_Ioc h

/-- sum_min_weight_eq_sum_card_threshold_arm2_Ioc. -/
theorem sum_min_weight_eq_sum_card_threshold_arm2_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ s ∈ Finset.Icc 1 t, ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_min_weight_eq_sum_card_threshold_filter_Ioc

/-- sum_sub_threshold_add_sum_min_weight_arm2_Ioc. -/
theorem sum_sub_threshold_add_sum_min_weight_arm2_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L - t)) + (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sub_threshold_add_sum_min_weight_filter_Ioc

/-- sum_min_weight_le_card_mul_arm2_Ioc. -/
theorem sum_min_weight_le_card_mul_arm2_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) t) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * t :=
  sum_min_weight_le_card_mul_filter_Ioc

/-- mul_card_threshold_le_sum_min_weight_arm2_Ioc. -/
theorem mul_card_threshold_le_sum_min_weight_arm2_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  mul_card_threshold_le_sum_min_weight_filter_Ioc

/-- sum_sub_threshold_eq_zero_iff_arm2_Ioc. -/
theorem sum_sub_threshold_eq_zero_iff_arm2_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L - t)) = 0 ↔ ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ t :=
  sum_sub_threshold_eq_zero_iff_filter_Ioc

/-- sum_min_weight_mono_threshold_arm2_Ioc. -/
theorem sum_min_weight_mono_threshold_arm2_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) s) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  sum_min_weight_mono_threshold_filter_Ioc h

/-- sum_min_weight_eq_sum_card_threshold_either_Ioc. -/
theorem sum_min_weight_eq_sum_card_threshold_either_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ s ∈ Finset.Icc 1 t, ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_min_weight_eq_sum_card_threshold_filter_Ioc

/-- sum_sub_threshold_add_sum_min_weight_either_Ioc. -/
theorem sum_sub_threshold_add_sum_min_weight_either_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L - t)) + (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sub_threshold_add_sum_min_weight_filter_Ioc

/-- sum_min_weight_le_card_mul_either_Ioc. -/
theorem sum_min_weight_le_card_mul_either_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) t) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * t :=
  sum_min_weight_le_card_mul_filter_Ioc

/-- mul_card_threshold_le_sum_min_weight_either_Ioc. -/
theorem mul_card_threshold_le_sum_min_weight_either_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  mul_card_threshold_le_sum_min_weight_filter_Ioc

/-- sum_sub_threshold_eq_zero_iff_either_Ioc. -/
theorem sum_sub_threshold_eq_zero_iff_either_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L - t)) = 0 ↔ ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ t :=
  sum_sub_threshold_eq_zero_iff_filter_Ioc

/-- sum_min_weight_mono_threshold_either_Ioc. -/
theorem sum_min_weight_mono_threshold_either_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) s) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  sum_min_weight_mono_threshold_filter_Ioc h

/-- sum_min_weight_eq_sum_card_threshold_both_Ioc. -/
theorem sum_min_weight_eq_sum_card_threshold_both_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ s ∈ Finset.Icc 1 t, ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_min_weight_eq_sum_card_threshold_filter_Ioc

/-- sum_sub_threshold_add_sum_min_weight_both_Ioc. -/
theorem sum_sub_threshold_add_sum_min_weight_both_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L - t)) + (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sub_threshold_add_sum_min_weight_filter_Ioc

/-- sum_min_weight_le_card_mul_both_Ioc. -/
theorem sum_min_weight_le_card_mul_both_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) t) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * t :=
  sum_min_weight_le_card_mul_filter_Ioc

/-- mul_card_threshold_le_sum_min_weight_both_Ioc. -/
theorem mul_card_threshold_le_sum_min_weight_both_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  mul_card_threshold_le_sum_min_weight_filter_Ioc

/-- sum_sub_threshold_eq_zero_iff_both_Ioc. -/
theorem sum_sub_threshold_eq_zero_iff_both_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L - t)) = 0 ↔ ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ t :=
  sum_sub_threshold_eq_zero_iff_filter_Ioc

/-- sum_min_weight_mono_threshold_both_Ioc. -/
theorem sum_min_weight_mono_threshold_both_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) s) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  sum_min_weight_mono_threshold_filter_Ioc h

/-- sum_min_weight_eq_sum_card_threshold_neither_Ioc. -/
theorem sum_min_weight_eq_sum_card_threshold_neither_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ s ∈ Finset.Icc 1 t, ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_min_weight_eq_sum_card_threshold_filter_Ioc

/-- sum_sub_threshold_add_sum_min_weight_neither_Ioc. -/
theorem sum_sub_threshold_add_sum_min_weight_neither_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L - t)) + (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sub_threshold_add_sum_min_weight_filter_Ioc

/-- sum_min_weight_le_card_mul_neither_Ioc. -/
theorem sum_min_weight_le_card_mul_neither_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) t) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * t :=
  sum_min_weight_le_card_mul_filter_Ioc

/-- mul_card_threshold_le_sum_min_weight_neither_Ioc. -/
theorem mul_card_threshold_le_sum_min_weight_neither_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  mul_card_threshold_le_sum_min_weight_filter_Ioc

/-- sum_sub_threshold_eq_zero_iff_neither_Ioc. -/
theorem sum_sub_threshold_eq_zero_iff_neither_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L - t)) = 0 ↔ ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ t :=
  sum_sub_threshold_eq_zero_iff_filter_Ioc

/-- sum_min_weight_mono_threshold_neither_Ioc. -/
theorem sum_min_weight_mono_threshold_neither_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) s) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  sum_min_weight_mono_threshold_filter_Ioc h

/-- sum_min_weight_eq_sum_card_threshold_exactlyOne_Ioc. -/
theorem sum_min_weight_eq_sum_card_threshold_exactlyOne_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ s ∈ Finset.Icc 1 t, ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_min_weight_eq_sum_card_threshold_filter_Ioc

/-- sum_sub_threshold_add_sum_min_weight_exactlyOne_Ioc. -/
theorem sum_sub_threshold_add_sum_min_weight_exactlyOne_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L - t)) + (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sub_threshold_add_sum_min_weight_filter_Ioc

/-- sum_min_weight_le_card_mul_exactlyOne_Ioc. -/
theorem sum_min_weight_le_card_mul_exactlyOne_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) t) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * t :=
  sum_min_weight_le_card_mul_filter_Ioc

/-- mul_card_threshold_le_sum_min_weight_exactlyOne_Ioc. -/
theorem mul_card_threshold_le_sum_min_weight_exactlyOne_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  mul_card_threshold_le_sum_min_weight_filter_Ioc

/-- sum_sub_threshold_eq_zero_iff_exactlyOne_Ioc. -/
theorem sum_sub_threshold_eq_zero_iff_exactlyOne_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L - t)) = 0 ↔ ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ t :=
  sum_sub_threshold_eq_zero_iff_filter_Ioc

/-- sum_min_weight_mono_threshold_exactlyOne_Ioc. -/
theorem sum_min_weight_mono_threshold_exactlyOne_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) s) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  sum_min_weight_mono_threshold_filter_Ioc h

/-- sum_min_weight_eq_sum_card_threshold_arm1Only_Ioc. -/
theorem sum_min_weight_eq_sum_card_threshold_arm1Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ s ∈ Finset.Icc 1 t, ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_min_weight_eq_sum_card_threshold_filter_Ioc

/-- sum_sub_threshold_add_sum_min_weight_arm1Only_Ioc. -/
theorem sum_sub_threshold_add_sum_min_weight_arm1Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L - t)) + (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sub_threshold_add_sum_min_weight_filter_Ioc

/-- sum_min_weight_le_card_mul_arm1Only_Ioc. -/
theorem sum_min_weight_le_card_mul_arm1Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) t) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * t :=
  sum_min_weight_le_card_mul_filter_Ioc

/-- mul_card_threshold_le_sum_min_weight_arm1Only_Ioc. -/
theorem mul_card_threshold_le_sum_min_weight_arm1Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  mul_card_threshold_le_sum_min_weight_filter_Ioc

/-- sum_sub_threshold_eq_zero_iff_arm1Only_Ioc. -/
theorem sum_sub_threshold_eq_zero_iff_arm1Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L - t)) = 0 ↔ ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ t :=
  sum_sub_threshold_eq_zero_iff_filter_Ioc

/-- sum_min_weight_mono_threshold_arm1Only_Ioc. -/
theorem sum_min_weight_mono_threshold_arm1Only_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) s) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  sum_min_weight_mono_threshold_filter_Ioc h

/-- sum_min_weight_eq_sum_card_threshold_arm2Only_Ioc. -/
theorem sum_min_weight_eq_sum_card_threshold_arm2Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ s ∈ Finset.Icc 1 t, ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_min_weight_eq_sum_card_threshold_filter_Ioc

/-- sum_sub_threshold_add_sum_min_weight_arm2Only_Ioc. -/
theorem sum_sub_threshold_add_sum_min_weight_arm2Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L - t)) + (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) t) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sub_threshold_add_sum_min_weight_filter_Ioc

/-- sum_min_weight_le_card_mul_arm2Only_Ioc. -/
theorem sum_min_weight_le_card_mul_arm2Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) t) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * t :=
  sum_min_weight_le_card_mul_filter_Ioc

/-- mul_card_threshold_le_sum_min_weight_arm2Only_Ioc. -/
theorem mul_card_threshold_le_sum_min_weight_arm2Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    t * ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  mul_card_threshold_le_sum_min_weight_filter_Ioc

/-- sum_sub_threshold_eq_zero_iff_arm2Only_Ioc. -/
theorem sum_sub_threshold_eq_zero_iff_arm2Only_Ioc {r J K t : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L - t)) = 0 ↔ ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ t :=
  sum_sub_threshold_eq_zero_iff_filter_Ioc

/-- sum_min_weight_mono_threshold_arm2Only_Ioc. -/
theorem sum_min_weight_mono_threshold_arm2Only_Ioc {r J K s t : ℕ} {f : ℕ → ℕ} (h : s ≤ t) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) s) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) t :=
  sum_min_weight_mono_threshold_filter_Ioc h

#print axioms sum_min_weight_eq_sum_card_threshold_filter_Ioc
#print axioms sum_sub_threshold_add_sum_min_weight_filter_Ioc
#print axioms sum_min_weight_le_card_mul_filter_Ioc
#print axioms mul_card_threshold_le_sum_min_weight_filter_Ioc
#print axioms sum_sub_threshold_eq_zero_iff_filter_Ioc
#print axioms sum_min_weight_mono_threshold_filter_Ioc
#print axioms sum_min_weight_eq_sum_card_threshold_both_Ioc

end B17SlopeTests
