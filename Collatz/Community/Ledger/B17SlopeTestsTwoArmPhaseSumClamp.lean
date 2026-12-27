import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumTruncation

/-!
# B17 slope tests: two-sided clamp over arm phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution
and one-sided truncation of an arbitrary nonnegative weight
over each arm phase in a horizon window.  Here is the
two-sided clamp `min (max (f L) a) b`: for `a ≤ b` its sum is
`a` times the phase cardinality plus the layer-cake sum of
the threshold counts strictly between the bounds, it lies
between `a * card` and `card * b`, it is monotone in each
bound separately, the clamped sum plus the upper excess is
the full sum plus the lower deficit, and it equals the full
sum when the weight lies between the bounds throughout.
This is not another fixed moment: the weight is arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: the clamped sum is the lower bound times the
cardinality plus the threshold counts between the bounds. -/
theorem sum_clamp_weight_eq_card_add_sum_card_threshold_filter_Ioc
    {p : ℕ → Prop} {J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (max (f L) a) b) =
      a * (Finset.filter p (Finset.Ioc J K)).card +
        ∑ s ∈ Finset.Icc (a + 1) b,
          ((Finset.filter p (Finset.Ioc J K)).filter
            (fun L => s ≤ f L)).card := by
  have h := sum_filter_Ioc_eq_sum_card_threshold
    (p := p) (J := J) (K := K) (M := b)
    (f := fun L => min (max (f L) a) b)
    (fun L _ => min_le_right _ _)
  have hunion : Finset.Icc 1 b =
      Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a)
      (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Icc] at hs1 hs2
    omega
  rw [h, hunion, Finset.sum_union hdisj]
  congr 1
  · trans ∑ _s ∈ Finset.Icc 1 a,
        (Finset.filter p (Finset.Ioc J K)).card
    · apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.mem_Icc] at hs
      congr 1
      apply Finset.filter_true_of_mem
      intro L _
      omega
    · simp [Finset.sum_const, Nat.card_Icc, mul_comm]
  · apply Finset.sum_congr rfl
    intro s hs
    simp only [Finset.mem_Icc] at hs
    congr 1
    apply Finset.filter_congr
    intro L _
    constructor <;> intro hL <;> omega

/-- Generic: the lower bound times the cardinality is at
most the clamped sum. -/
theorem card_mul_le_sum_clamp_weight_filter_Ioc
    {p : ℕ → Prop} {J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    a * (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (max (f L) a) b := by
  calc a * (Finset.filter p (Finset.Ioc J K)).card
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), a := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          min (max (f L) a) b :=
        Finset.sum_le_sum (fun L _ => by omega)

/-- Generic: the clamped sum is at most the cardinality
times the upper bound. -/
theorem sum_clamp_weight_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K a b : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (max (f L) a) b) ≤
      (Finset.filter p (Finset.Ioc J K)).card * b := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (max (f L) a) b)
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), b :=
        Finset.sum_le_sum (fun L _ => min_le_right _ _)
    _ = (Finset.filter p (Finset.Ioc J K)).card * b := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: the clamped sum is monotone in the lower
bound. -/
theorem sum_clamp_weight_mono_lower_filter_Ioc
    {p : ℕ → Prop} {J K a a' b : ℕ} {f : ℕ → ℕ}
    (h : a ≤ a') :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (max (f L) a) b) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (max (f L) a') b :=
  Finset.sum_le_sum (fun L _ => by omega)

/-- Generic: the clamped sum is monotone in the upper
bound. -/
theorem sum_clamp_weight_mono_upper_filter_Ioc
    {p : ℕ → Prop} {J K a b b' : ℕ} {f : ℕ → ℕ}
    (h : b ≤ b') :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (max (f L) a) b) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (max (f L) a) b' :=
  Finset.sum_le_sum (fun L _ => by omega)

/-- Generic: clamped sum plus upper excess equals full sum
plus lower deficit. -/
theorem sum_clamp_weight_add_sum_excess_eq_filter_Ioc
    {p : ℕ → Prop} {J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (max (f L) a) b) +
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L - b)) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (a - f L) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  omega

/-- Generic: if the weight lies between the bounds
throughout, the clamped sum is the full sum. -/
theorem sum_clamp_weight_eq_sum_of_bounds_filter_Ioc
    {p : ℕ → Prop} {J K a b : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      a ≤ f L ∧ f L ≤ b) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (max (f L) a) b) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  apply Finset.sum_congr rfl
  intro L hL
  have hL' := h L hL
  omega


/-- sum_clamp_weight_eq_card_add_sum_card_threshold_arm1_Ioc. -/
theorem sum_clamp_weight_eq_card_add_sum_card_threshold_arm1_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = a * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card + ∑ s ∈ Finset.Icc (a + 1) b, ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_clamp_weight_eq_card_add_sum_card_threshold_filter_Ioc hab

/-- card_mul_le_sum_clamp_weight_arm1_Ioc. -/
theorem card_mul_le_sum_clamp_weight_arm1_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    a * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) :=
  card_mul_le_sum_clamp_weight_filter_Ioc hab

/-- sum_clamp_weight_le_card_mul_arm1_Ioc. -/
theorem sum_clamp_weight_le_card_mul_arm1_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * b :=
  sum_clamp_weight_le_card_mul_filter_Ioc

/-- sum_clamp_weight_mono_lower_arm1_Ioc. -/
theorem sum_clamp_weight_mono_lower_arm1_Ioc {r J K a a' b : ℕ} {f : ℕ → ℕ} (h : a ≤ a') :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (max (f L) a') b :=
  sum_clamp_weight_mono_lower_filter_Ioc h

/-- sum_clamp_weight_mono_upper_arm1_Ioc. -/
theorem sum_clamp_weight_mono_upper_arm1_Ioc {r J K a b b' : ℕ} {f : ℕ → ℕ} (h : b ≤ b') :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b' :=
  sum_clamp_weight_mono_upper_filter_Ioc h

/-- sum_clamp_weight_add_sum_excess_eq_arm1_Ioc. -/
theorem sum_clamp_weight_add_sum_excess_eq_arm1_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) + (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L - b)) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (a - f L) :=
  sum_clamp_weight_add_sum_excess_eq_filter_Ioc hab

/-- sum_clamp_weight_eq_sum_of_bounds_arm1_Ioc. -/
theorem sum_clamp_weight_eq_sum_of_bounds_arm1_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ≤ f L ∧ f L ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_clamp_weight_eq_sum_of_bounds_filter_Ioc h

/-- sum_clamp_weight_eq_card_add_sum_card_threshold_arm2_Ioc. -/
theorem sum_clamp_weight_eq_card_add_sum_card_threshold_arm2_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = a * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card + ∑ s ∈ Finset.Icc (a + 1) b, ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_clamp_weight_eq_card_add_sum_card_threshold_filter_Ioc hab

/-- card_mul_le_sum_clamp_weight_arm2_Ioc. -/
theorem card_mul_le_sum_clamp_weight_arm2_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    a * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) :=
  card_mul_le_sum_clamp_weight_filter_Ioc hab

/-- sum_clamp_weight_le_card_mul_arm2_Ioc. -/
theorem sum_clamp_weight_le_card_mul_arm2_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * b :=
  sum_clamp_weight_le_card_mul_filter_Ioc

/-- sum_clamp_weight_mono_lower_arm2_Ioc. -/
theorem sum_clamp_weight_mono_lower_arm2_Ioc {r J K a a' b : ℕ} {f : ℕ → ℕ} (h : a ≤ a') :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (max (f L) a') b :=
  sum_clamp_weight_mono_lower_filter_Ioc h

/-- sum_clamp_weight_mono_upper_arm2_Ioc. -/
theorem sum_clamp_weight_mono_upper_arm2_Ioc {r J K a b b' : ℕ} {f : ℕ → ℕ} (h : b ≤ b') :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b' :=
  sum_clamp_weight_mono_upper_filter_Ioc h

/-- sum_clamp_weight_add_sum_excess_eq_arm2_Ioc. -/
theorem sum_clamp_weight_add_sum_excess_eq_arm2_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) + (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L - b)) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (a - f L) :=
  sum_clamp_weight_add_sum_excess_eq_filter_Ioc hab

/-- sum_clamp_weight_eq_sum_of_bounds_arm2_Ioc. -/
theorem sum_clamp_weight_eq_sum_of_bounds_arm2_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ≤ f L ∧ f L ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_clamp_weight_eq_sum_of_bounds_filter_Ioc h

/-- sum_clamp_weight_eq_card_add_sum_card_threshold_either_Ioc. -/
theorem sum_clamp_weight_eq_card_add_sum_card_threshold_either_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = a * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card + ∑ s ∈ Finset.Icc (a + 1) b, ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_clamp_weight_eq_card_add_sum_card_threshold_filter_Ioc hab

/-- card_mul_le_sum_clamp_weight_either_Ioc. -/
theorem card_mul_le_sum_clamp_weight_either_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    a * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) :=
  card_mul_le_sum_clamp_weight_filter_Ioc hab

/-- sum_clamp_weight_le_card_mul_either_Ioc. -/
theorem sum_clamp_weight_le_card_mul_either_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * b :=
  sum_clamp_weight_le_card_mul_filter_Ioc

/-- sum_clamp_weight_mono_lower_either_Ioc. -/
theorem sum_clamp_weight_mono_lower_either_Ioc {r J K a a' b : ℕ} {f : ℕ → ℕ} (h : a ≤ a') :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a') b :=
  sum_clamp_weight_mono_lower_filter_Ioc h

/-- sum_clamp_weight_mono_upper_either_Ioc. -/
theorem sum_clamp_weight_mono_upper_either_Ioc {r J K a b b' : ℕ} {f : ℕ → ℕ} (h : b ≤ b') :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b' :=
  sum_clamp_weight_mono_upper_filter_Ioc h

/-- sum_clamp_weight_add_sum_excess_eq_either_Ioc. -/
theorem sum_clamp_weight_add_sum_excess_eq_either_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) + (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L - b)) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (a - f L) :=
  sum_clamp_weight_add_sum_excess_eq_filter_Ioc hab

/-- sum_clamp_weight_eq_sum_of_bounds_either_Ioc. -/
theorem sum_clamp_weight_eq_sum_of_bounds_either_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ≤ f L ∧ f L ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_clamp_weight_eq_sum_of_bounds_filter_Ioc h

/-- sum_clamp_weight_eq_card_add_sum_card_threshold_both_Ioc. -/
theorem sum_clamp_weight_eq_card_add_sum_card_threshold_both_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = a * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card + ∑ s ∈ Finset.Icc (a + 1) b, ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_clamp_weight_eq_card_add_sum_card_threshold_filter_Ioc hab

/-- card_mul_le_sum_clamp_weight_both_Ioc. -/
theorem card_mul_le_sum_clamp_weight_both_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    a * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) :=
  card_mul_le_sum_clamp_weight_filter_Ioc hab

/-- sum_clamp_weight_le_card_mul_both_Ioc. -/
theorem sum_clamp_weight_le_card_mul_both_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * b :=
  sum_clamp_weight_le_card_mul_filter_Ioc

/-- sum_clamp_weight_mono_lower_both_Ioc. -/
theorem sum_clamp_weight_mono_lower_both_Ioc {r J K a a' b : ℕ} {f : ℕ → ℕ} (h : a ≤ a') :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (max (f L) a') b :=
  sum_clamp_weight_mono_lower_filter_Ioc h

/-- sum_clamp_weight_mono_upper_both_Ioc. -/
theorem sum_clamp_weight_mono_upper_both_Ioc {r J K a b b' : ℕ} {f : ℕ → ℕ} (h : b ≤ b') :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b' :=
  sum_clamp_weight_mono_upper_filter_Ioc h

/-- sum_clamp_weight_add_sum_excess_eq_both_Ioc. -/
theorem sum_clamp_weight_add_sum_excess_eq_both_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) + (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L - b)) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (a - f L) :=
  sum_clamp_weight_add_sum_excess_eq_filter_Ioc hab

/-- sum_clamp_weight_eq_sum_of_bounds_both_Ioc. -/
theorem sum_clamp_weight_eq_sum_of_bounds_both_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ≤ f L ∧ f L ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_clamp_weight_eq_sum_of_bounds_filter_Ioc h

/-- sum_clamp_weight_eq_card_add_sum_card_threshold_neither_Ioc. -/
theorem sum_clamp_weight_eq_card_add_sum_card_threshold_neither_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = a * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card + ∑ s ∈ Finset.Icc (a + 1) b, ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_clamp_weight_eq_card_add_sum_card_threshold_filter_Ioc hab

/-- card_mul_le_sum_clamp_weight_neither_Ioc. -/
theorem card_mul_le_sum_clamp_weight_neither_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    a * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) :=
  card_mul_le_sum_clamp_weight_filter_Ioc hab

/-- sum_clamp_weight_le_card_mul_neither_Ioc. -/
theorem sum_clamp_weight_le_card_mul_neither_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * b :=
  sum_clamp_weight_le_card_mul_filter_Ioc

/-- sum_clamp_weight_mono_lower_neither_Ioc. -/
theorem sum_clamp_weight_mono_lower_neither_Ioc {r J K a a' b : ℕ} {f : ℕ → ℕ} (h : a ≤ a') :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a') b :=
  sum_clamp_weight_mono_lower_filter_Ioc h

/-- sum_clamp_weight_mono_upper_neither_Ioc. -/
theorem sum_clamp_weight_mono_upper_neither_Ioc {r J K a b b' : ℕ} {f : ℕ → ℕ} (h : b ≤ b') :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b' :=
  sum_clamp_weight_mono_upper_filter_Ioc h

/-- sum_clamp_weight_add_sum_excess_eq_neither_Ioc. -/
theorem sum_clamp_weight_add_sum_excess_eq_neither_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) + (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L - b)) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (a - f L) :=
  sum_clamp_weight_add_sum_excess_eq_filter_Ioc hab

/-- sum_clamp_weight_eq_sum_of_bounds_neither_Ioc. -/
theorem sum_clamp_weight_eq_sum_of_bounds_neither_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ≤ f L ∧ f L ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_clamp_weight_eq_sum_of_bounds_filter_Ioc h

/-- sum_clamp_weight_eq_card_add_sum_card_threshold_exactlyOne_Ioc. -/
theorem sum_clamp_weight_eq_card_add_sum_card_threshold_exactlyOne_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = a * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card + ∑ s ∈ Finset.Icc (a + 1) b, ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_clamp_weight_eq_card_add_sum_card_threshold_filter_Ioc hab

/-- card_mul_le_sum_clamp_weight_exactlyOne_Ioc. -/
theorem card_mul_le_sum_clamp_weight_exactlyOne_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    a * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) :=
  card_mul_le_sum_clamp_weight_filter_Ioc hab

/-- sum_clamp_weight_le_card_mul_exactlyOne_Ioc. -/
theorem sum_clamp_weight_le_card_mul_exactlyOne_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * b :=
  sum_clamp_weight_le_card_mul_filter_Ioc

/-- sum_clamp_weight_mono_lower_exactlyOne_Ioc. -/
theorem sum_clamp_weight_mono_lower_exactlyOne_Ioc {r J K a a' b : ℕ} {f : ℕ → ℕ} (h : a ≤ a') :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (max (f L) a') b :=
  sum_clamp_weight_mono_lower_filter_Ioc h

/-- sum_clamp_weight_mono_upper_exactlyOne_Ioc. -/
theorem sum_clamp_weight_mono_upper_exactlyOne_Ioc {r J K a b b' : ℕ} {f : ℕ → ℕ} (h : b ≤ b') :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b' :=
  sum_clamp_weight_mono_upper_filter_Ioc h

/-- sum_clamp_weight_add_sum_excess_eq_exactlyOne_Ioc. -/
theorem sum_clamp_weight_add_sum_excess_eq_exactlyOne_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) + (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L - b)) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (a - f L) :=
  sum_clamp_weight_add_sum_excess_eq_filter_Ioc hab

/-- sum_clamp_weight_eq_sum_of_bounds_exactlyOne_Ioc. -/
theorem sum_clamp_weight_eq_sum_of_bounds_exactlyOne_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ≤ f L ∧ f L ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_clamp_weight_eq_sum_of_bounds_filter_Ioc h

/-- sum_clamp_weight_eq_card_add_sum_card_threshold_arm1Only_Ioc. -/
theorem sum_clamp_weight_eq_card_add_sum_card_threshold_arm1Only_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = a * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card + ∑ s ∈ Finset.Icc (a + 1) b, ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_clamp_weight_eq_card_add_sum_card_threshold_filter_Ioc hab

/-- card_mul_le_sum_clamp_weight_arm1Only_Ioc. -/
theorem card_mul_le_sum_clamp_weight_arm1Only_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    a * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) :=
  card_mul_le_sum_clamp_weight_filter_Ioc hab

/-- sum_clamp_weight_le_card_mul_arm1Only_Ioc. -/
theorem sum_clamp_weight_le_card_mul_arm1Only_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * b :=
  sum_clamp_weight_le_card_mul_filter_Ioc

/-- sum_clamp_weight_mono_lower_arm1Only_Ioc. -/
theorem sum_clamp_weight_mono_lower_arm1Only_Ioc {r J K a a' b : ℕ} {f : ℕ → ℕ} (h : a ≤ a') :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a') b :=
  sum_clamp_weight_mono_lower_filter_Ioc h

/-- sum_clamp_weight_mono_upper_arm1Only_Ioc. -/
theorem sum_clamp_weight_mono_upper_arm1Only_Ioc {r J K a b b' : ℕ} {f : ℕ → ℕ} (h : b ≤ b') :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b' :=
  sum_clamp_weight_mono_upper_filter_Ioc h

/-- sum_clamp_weight_add_sum_excess_eq_arm1Only_Ioc. -/
theorem sum_clamp_weight_add_sum_excess_eq_arm1Only_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) + (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L - b)) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (a - f L) :=
  sum_clamp_weight_add_sum_excess_eq_filter_Ioc hab

/-- sum_clamp_weight_eq_sum_of_bounds_arm1Only_Ioc. -/
theorem sum_clamp_weight_eq_sum_of_bounds_arm1Only_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ≤ f L ∧ f L ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_clamp_weight_eq_sum_of_bounds_filter_Ioc h

/-- sum_clamp_weight_eq_card_add_sum_card_threshold_arm2Only_Ioc. -/
theorem sum_clamp_weight_eq_card_add_sum_card_threshold_arm2Only_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = a * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card + ∑ s ∈ Finset.Icc (a + 1) b, ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  sum_clamp_weight_eq_card_add_sum_card_threshold_filter_Ioc hab

/-- card_mul_le_sum_clamp_weight_arm2Only_Ioc. -/
theorem card_mul_le_sum_clamp_weight_arm2Only_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    a * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) :=
  card_mul_le_sum_clamp_weight_filter_Ioc hab

/-- sum_clamp_weight_le_card_mul_arm2Only_Ioc. -/
theorem sum_clamp_weight_le_card_mul_arm2Only_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * b :=
  sum_clamp_weight_le_card_mul_filter_Ioc

/-- sum_clamp_weight_mono_lower_arm2Only_Ioc. -/
theorem sum_clamp_weight_mono_lower_arm2Only_Ioc {r J K a a' b : ℕ} {f : ℕ → ℕ} (h : a ≤ a') :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a') b :=
  sum_clamp_weight_mono_lower_filter_Ioc h

/-- sum_clamp_weight_mono_upper_arm2Only_Ioc. -/
theorem sum_clamp_weight_mono_upper_arm2Only_Ioc {r J K a b b' : ℕ} {f : ℕ → ℕ} (h : b ≤ b') :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b' :=
  sum_clamp_weight_mono_upper_filter_Ioc h

/-- sum_clamp_weight_add_sum_excess_eq_arm2Only_Ioc. -/
theorem sum_clamp_weight_add_sum_excess_eq_arm2Only_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (hab : a ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) + (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L - b)) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (a - f L) :=
  sum_clamp_weight_add_sum_excess_eq_filter_Ioc hab

/-- sum_clamp_weight_eq_sum_of_bounds_arm2Only_Ioc. -/
theorem sum_clamp_weight_eq_sum_of_bounds_arm2Only_Ioc {r J K a b : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ≤ f L ∧ f L ≤ b) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (max (f L) a) b) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_clamp_weight_eq_sum_of_bounds_filter_Ioc h

#print axioms sum_clamp_weight_eq_card_add_sum_card_threshold_filter_Ioc
#print axioms card_mul_le_sum_clamp_weight_filter_Ioc
#print axioms sum_clamp_weight_le_card_mul_filter_Ioc
#print axioms sum_clamp_weight_mono_lower_filter_Ioc
#print axioms sum_clamp_weight_mono_upper_filter_Ioc
#print axioms sum_clamp_weight_add_sum_excess_eq_filter_Ioc
#print axioms sum_clamp_weight_eq_sum_of_bounds_filter_Ioc
#print axioms sum_clamp_weight_eq_card_add_sum_card_threshold_both_Ioc

end B17SlopeTests
