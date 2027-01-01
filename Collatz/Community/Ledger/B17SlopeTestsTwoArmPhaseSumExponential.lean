import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumVariance

/-!
# B17 slope tests: exponential phase sums

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product and variance algebra of arbitrary
nonnegative weights over each arm phase in a horizon window.
Here are the exponential-weight identities for arbitrary base
`a`, shift `c` and weights `f g : ℕ → ℕ`: shifting the exponent
by `c` scales the phase sum by `a ^ c`, the successor-exponent
sum and its excess over the original sum, the cardinality lower
bound and the pointwise-bound upper bound for `1 ≤ a`,
monotonicity in the exponent weight, positivity on a nonempty
phase, and splitting a sum of exponents into a product.  This
is not another fixed moment: base, shift and both weights are
arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: shifting the exponent by a constant scales the sum. -/
theorem sum_pow_add_const_filter_Ioc
    {p : ℕ → Prop} {J K a c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L + c)) =
      a ^ c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L) := by
  have h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      a ^ (f L + c) = a ^ c * a ^ (f L) :=
    fun L _ => by rw [pow_add]; ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]

/-- Generic: successor exponent scales the sum by the base. -/
theorem sum_pow_succ_filter_Ioc
    {p : ℕ → Prop} {J K a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L + 1)) =
      a * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L) := by
  have h := sum_pow_add_const_filter_Ioc (p := p) (J := J) (K := K)
    (a := a) (c := 1) (f := f)
  simpa using h

/-- Generic: successor excess plus the original sum. -/
theorem sum_pow_succ_sub_add_filter_Ioc
    {p : ℕ → Prop} {J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (a ^ (f L + 1) - a ^ (f L))) +
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L)) =
      a * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L) := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (a ^ (f L + 1) - a ^ (f L))) +
        (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L))
      = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun L _ =>
          Nat.sub_add_cancel
            (pow_le_pow_right₀ ha (Nat.le_succ (f L))))
    _ = a * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L) :=
        sum_pow_succ_filter_Ioc

/-- Generic: phase cardinality is at most the exponential sum. -/
theorem card_le_sum_pow_filter_Ioc
    {p : ℕ → Prop} {J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L) := by
  calc (Finset.filter p (Finset.Ioc J K)).card
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 :=
        by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    _ ≤ ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L) :=
        Finset.sum_le_sum (fun L _ => pow_pos (show 0 < a from ha) (f L))

/-- Generic: pointwise exponent bound bounds the exponential sum. -/
theorem sum_pow_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K a M : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a)
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card * a ^ M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L))
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ M :=
        Finset.sum_le_sum (fun L hL =>
          pow_le_pow_right₀ ha (h L hL))
    _ = (Finset.filter p (Finset.Ioc J K)).card * a ^ M := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- Generic: exponential sum is monotone in the exponent weight. -/
theorem sum_pow_mono_filter_Ioc
    {p : ℕ → Prop} {J K a : ℕ} {f g : ℕ → ℕ} (ha : 1 ≤ a)
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (g L) :=
  Finset.sum_le_sum (fun L hL => pow_le_pow_right₀ ha (h L hL))

/-- Generic: exponential sum over a nonempty phase is positive. -/
theorem sum_pow_pos_filter_Ioc
    {p : ℕ → Prop} {J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a)
    (hS : (Finset.filter p (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L) :=
  Finset.sum_pos (fun L _ => pow_pos ha (f L)) hS

/-- Generic: a sum of exponents splits into a product. -/
theorem sum_pow_add_weight_filter_Ioc
    {p : ℕ → Prop} {J K a : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), a ^ (f L + g L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        a ^ (f L) * a ^ (g L) :=
  Finset.sum_congr rfl (fun L _ => pow_add a (f L) (g L))


/-- sum_pow_add_const_arm1_Ioc. -/
theorem sum_pow_add_const_arm1_Ioc {r J K a c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L + c)) = a ^ c * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_add_const_filter_Ioc

/-- sum_pow_succ_arm1_Ioc. -/
theorem sum_pow_succ_arm1_Ioc {r J K a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L + 1)) = a * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_filter_Ioc

/-- sum_pow_succ_sub_add_arm1_Ioc. -/
theorem sum_pow_succ_sub_add_arm1_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (a ^ (f L + 1) - a ^ (f L))) + (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L)) = a * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_sub_add_filter_Ioc ha

/-- card_le_sum_pow_arm1_Ioc. -/
theorem card_le_sum_pow_arm1_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  card_le_sum_pow_filter_Ioc ha

/-- sum_pow_le_card_mul_arm1_Ioc. -/
theorem sum_pow_le_card_mul_arm1_Ioc {r J K a M : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * a ^ M :=
  sum_pow_le_card_mul_filter_Ioc ha h

/-- sum_pow_mono_arm1_Ioc. -/
theorem sum_pow_mono_arm1_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (g L) :=
  sum_pow_mono_filter_Ioc ha h

/-- sum_pow_pos_arm1_Ioc. -/
theorem sum_pow_pos_arm1_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (hS : (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_pos_filter_Ioc ha hS

/-- sum_pow_add_weight_arm1_Ioc. -/
theorem sum_pow_add_weight_arm1_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L + g L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), a ^ (f L) * a ^ (g L) :=
  sum_pow_add_weight_filter_Ioc

/-- sum_pow_add_const_arm2_Ioc. -/
theorem sum_pow_add_const_arm2_Ioc {r J K a c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L + c)) = a ^ c * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_add_const_filter_Ioc

/-- sum_pow_succ_arm2_Ioc. -/
theorem sum_pow_succ_arm2_Ioc {r J K a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L + 1)) = a * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_filter_Ioc

/-- sum_pow_succ_sub_add_arm2_Ioc. -/
theorem sum_pow_succ_sub_add_arm2_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (a ^ (f L + 1) - a ^ (f L))) + (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L)) = a * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_sub_add_filter_Ioc ha

/-- card_le_sum_pow_arm2_Ioc. -/
theorem card_le_sum_pow_arm2_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  card_le_sum_pow_filter_Ioc ha

/-- sum_pow_le_card_mul_arm2_Ioc. -/
theorem sum_pow_le_card_mul_arm2_Ioc {r J K a M : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * a ^ M :=
  sum_pow_le_card_mul_filter_Ioc ha h

/-- sum_pow_mono_arm2_Ioc. -/
theorem sum_pow_mono_arm2_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (g L) :=
  sum_pow_mono_filter_Ioc ha h

/-- sum_pow_pos_arm2_Ioc. -/
theorem sum_pow_pos_arm2_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (hS : (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_pos_filter_Ioc ha hS

/-- sum_pow_add_weight_arm2_Ioc. -/
theorem sum_pow_add_weight_arm2_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L + g L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), a ^ (f L) * a ^ (g L) :=
  sum_pow_add_weight_filter_Ioc

/-- sum_pow_add_const_either_Ioc. -/
theorem sum_pow_add_const_either_Ioc {r J K a c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L + c)) = a ^ c * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_add_const_filter_Ioc

/-- sum_pow_succ_either_Ioc. -/
theorem sum_pow_succ_either_Ioc {r J K a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L + 1)) = a * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_filter_Ioc

/-- sum_pow_succ_sub_add_either_Ioc. -/
theorem sum_pow_succ_sub_add_either_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (a ^ (f L + 1) - a ^ (f L))) + (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) = a * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_sub_add_filter_Ioc ha

/-- card_le_sum_pow_either_Ioc. -/
theorem card_le_sum_pow_either_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  card_le_sum_pow_filter_Ioc ha

/-- sum_pow_le_card_mul_either_Ioc. -/
theorem sum_pow_le_card_mul_either_Ioc {r J K a M : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * a ^ M :=
  sum_pow_le_card_mul_filter_Ioc ha h

/-- sum_pow_mono_either_Ioc. -/
theorem sum_pow_mono_either_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (g L) :=
  sum_pow_mono_filter_Ioc ha h

/-- sum_pow_pos_either_Ioc. -/
theorem sum_pow_pos_either_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (hS : (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_pos_filter_Ioc ha hS

/-- sum_pow_add_weight_either_Ioc. -/
theorem sum_pow_add_weight_either_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L + g L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) * a ^ (g L) :=
  sum_pow_add_weight_filter_Ioc

/-- sum_pow_add_const_both_Ioc. -/
theorem sum_pow_add_const_both_Ioc {r J K a c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L + c)) = a ^ c * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_add_const_filter_Ioc

/-- sum_pow_succ_both_Ioc. -/
theorem sum_pow_succ_both_Ioc {r J K a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L + 1)) = a * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_filter_Ioc

/-- sum_pow_succ_sub_add_both_Ioc. -/
theorem sum_pow_succ_sub_add_both_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (a ^ (f L + 1) - a ^ (f L))) + (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) = a * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_sub_add_filter_Ioc ha

/-- card_le_sum_pow_both_Ioc. -/
theorem card_le_sum_pow_both_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  card_le_sum_pow_filter_Ioc ha

/-- sum_pow_le_card_mul_both_Ioc. -/
theorem sum_pow_le_card_mul_both_Ioc {r J K a M : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * a ^ M :=
  sum_pow_le_card_mul_filter_Ioc ha h

/-- sum_pow_mono_both_Ioc. -/
theorem sum_pow_mono_both_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (g L) :=
  sum_pow_mono_filter_Ioc ha h

/-- sum_pow_pos_both_Ioc. -/
theorem sum_pow_pos_both_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (hS : (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_pos_filter_Ioc ha hS

/-- sum_pow_add_weight_both_Ioc. -/
theorem sum_pow_add_weight_both_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L + g L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), a ^ (f L) * a ^ (g L) :=
  sum_pow_add_weight_filter_Ioc

/-- sum_pow_add_const_neither_Ioc. -/
theorem sum_pow_add_const_neither_Ioc {r J K a c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L + c)) = a ^ c * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_add_const_filter_Ioc

/-- sum_pow_succ_neither_Ioc. -/
theorem sum_pow_succ_neither_Ioc {r J K a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L + 1)) = a * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_filter_Ioc

/-- sum_pow_succ_sub_add_neither_Ioc. -/
theorem sum_pow_succ_sub_add_neither_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (a ^ (f L + 1) - a ^ (f L))) + (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) = a * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_sub_add_filter_Ioc ha

/-- card_le_sum_pow_neither_Ioc. -/
theorem card_le_sum_pow_neither_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  card_le_sum_pow_filter_Ioc ha

/-- sum_pow_le_card_mul_neither_Ioc. -/
theorem sum_pow_le_card_mul_neither_Ioc {r J K a M : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * a ^ M :=
  sum_pow_le_card_mul_filter_Ioc ha h

/-- sum_pow_mono_neither_Ioc. -/
theorem sum_pow_mono_neither_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (g L) :=
  sum_pow_mono_filter_Ioc ha h

/-- sum_pow_pos_neither_Ioc. -/
theorem sum_pow_pos_neither_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (hS : (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_pos_filter_Ioc ha hS

/-- sum_pow_add_weight_neither_Ioc. -/
theorem sum_pow_add_weight_neither_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L + g L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), a ^ (f L) * a ^ (g L) :=
  sum_pow_add_weight_filter_Ioc

/-- sum_pow_add_const_exactlyOne_Ioc. -/
theorem sum_pow_add_const_exactlyOne_Ioc {r J K a c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L + c)) = a ^ c * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_add_const_filter_Ioc

/-- sum_pow_succ_exactlyOne_Ioc. -/
theorem sum_pow_succ_exactlyOne_Ioc {r J K a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L + 1)) = a * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_filter_Ioc

/-- sum_pow_succ_sub_add_exactlyOne_Ioc. -/
theorem sum_pow_succ_sub_add_exactlyOne_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (a ^ (f L + 1) - a ^ (f L))) + (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) = a * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_sub_add_filter_Ioc ha

/-- card_le_sum_pow_exactlyOne_Ioc. -/
theorem card_le_sum_pow_exactlyOne_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  card_le_sum_pow_filter_Ioc ha

/-- sum_pow_le_card_mul_exactlyOne_Ioc. -/
theorem sum_pow_le_card_mul_exactlyOne_Ioc {r J K a M : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * a ^ M :=
  sum_pow_le_card_mul_filter_Ioc ha h

/-- sum_pow_mono_exactlyOne_Ioc. -/
theorem sum_pow_mono_exactlyOne_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (g L) :=
  sum_pow_mono_filter_Ioc ha h

/-- sum_pow_pos_exactlyOne_Ioc. -/
theorem sum_pow_pos_exactlyOne_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (hS : (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_pos_filter_Ioc ha hS

/-- sum_pow_add_weight_exactlyOne_Ioc. -/
theorem sum_pow_add_weight_exactlyOne_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L + g L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), a ^ (f L) * a ^ (g L) :=
  sum_pow_add_weight_filter_Ioc

/-- sum_pow_add_const_arm1Only_Ioc. -/
theorem sum_pow_add_const_arm1Only_Ioc {r J K a c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L + c)) = a ^ c * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_add_const_filter_Ioc

/-- sum_pow_succ_arm1Only_Ioc. -/
theorem sum_pow_succ_arm1Only_Ioc {r J K a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L + 1)) = a * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_filter_Ioc

/-- sum_pow_succ_sub_add_arm1Only_Ioc. -/
theorem sum_pow_succ_sub_add_arm1Only_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (a ^ (f L + 1) - a ^ (f L))) + (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) = a * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_sub_add_filter_Ioc ha

/-- card_le_sum_pow_arm1Only_Ioc. -/
theorem card_le_sum_pow_arm1Only_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  card_le_sum_pow_filter_Ioc ha

/-- sum_pow_le_card_mul_arm1Only_Ioc. -/
theorem sum_pow_le_card_mul_arm1Only_Ioc {r J K a M : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * a ^ M :=
  sum_pow_le_card_mul_filter_Ioc ha h

/-- sum_pow_mono_arm1Only_Ioc. -/
theorem sum_pow_mono_arm1Only_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (g L) :=
  sum_pow_mono_filter_Ioc ha h

/-- sum_pow_pos_arm1Only_Ioc. -/
theorem sum_pow_pos_arm1Only_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (hS : (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_pos_filter_Ioc ha hS

/-- sum_pow_add_weight_arm1Only_Ioc. -/
theorem sum_pow_add_weight_arm1Only_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L + g L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) * a ^ (g L) :=
  sum_pow_add_weight_filter_Ioc

/-- sum_pow_add_const_arm2Only_Ioc. -/
theorem sum_pow_add_const_arm2Only_Ioc {r J K a c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L + c)) = a ^ c * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_add_const_filter_Ioc

/-- sum_pow_succ_arm2Only_Ioc. -/
theorem sum_pow_succ_arm2Only_Ioc {r J K a : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L + 1)) = a * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_filter_Ioc

/-- sum_pow_succ_sub_add_arm2Only_Ioc. -/
theorem sum_pow_succ_sub_add_arm2Only_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (a ^ (f L + 1) - a ^ (f L))) + (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) = a * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_succ_sub_add_filter_Ioc ha

/-- card_le_sum_pow_arm2Only_Ioc. -/
theorem card_le_sum_pow_arm2Only_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  card_le_sum_pow_filter_Ioc ha

/-- sum_pow_le_card_mul_arm2Only_Ioc. -/
theorem sum_pow_le_card_mul_arm2Only_Ioc {r J K a M : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * a ^ M :=
  sum_pow_le_card_mul_filter_Ioc ha h

/-- sum_pow_mono_arm2Only_Ioc. -/
theorem sum_pow_mono_arm2Only_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} (ha : 1 ≤ a) (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (g L) :=
  sum_pow_mono_filter_Ioc ha h

/-- sum_pow_pos_arm2Only_Ioc. -/
theorem sum_pow_pos_arm2Only_Ioc {r J K a : ℕ} {f : ℕ → ℕ} (ha : 1 ≤ a) (hS : (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) :=
  sum_pow_pos_filter_Ioc ha hS

/-- sum_pow_add_weight_arm2Only_Ioc. -/
theorem sum_pow_add_weight_arm2Only_Ioc {r J K a : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L + g L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), a ^ (f L) * a ^ (g L) :=
  sum_pow_add_weight_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_pow_add_const_filter_Ioc

#print axioms B17SlopeTests.sum_pow_succ_filter_Ioc

#print axioms B17SlopeTests.sum_pow_succ_sub_add_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_pow_filter_Ioc

#print axioms B17SlopeTests.sum_pow_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_pow_mono_filter_Ioc

#print axioms B17SlopeTests.sum_pow_pos_filter_Ioc

#print axioms B17SlopeTests.sum_pow_add_weight_filter_Ioc

#print axioms B17SlopeTests.sum_pow_add_const_arm1_Ioc

#print axioms B17SlopeTests.sum_pow_succ_arm1_Ioc

#print axioms B17SlopeTests.sum_pow_succ_sub_add_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_pow_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_pow_mono_arm1_Ioc

#print axioms B17SlopeTests.sum_pow_pos_arm1_Ioc

#print axioms B17SlopeTests.sum_pow_add_weight_arm1_Ioc

#print axioms B17SlopeTests.sum_pow_add_const_arm2_Ioc

#print axioms B17SlopeTests.sum_pow_succ_arm2_Ioc

#print axioms B17SlopeTests.sum_pow_succ_sub_add_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_pow_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_pow_mono_arm2_Ioc

#print axioms B17SlopeTests.sum_pow_pos_arm2_Ioc

#print axioms B17SlopeTests.sum_pow_add_weight_arm2_Ioc

#print axioms B17SlopeTests.sum_pow_add_const_either_Ioc

#print axioms B17SlopeTests.sum_pow_succ_either_Ioc

#print axioms B17SlopeTests.sum_pow_succ_sub_add_either_Ioc

#print axioms B17SlopeTests.card_le_sum_pow_either_Ioc

#print axioms B17SlopeTests.sum_pow_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_pow_mono_either_Ioc

#print axioms B17SlopeTests.sum_pow_pos_either_Ioc

#print axioms B17SlopeTests.sum_pow_add_weight_either_Ioc

#print axioms B17SlopeTests.sum_pow_add_const_both_Ioc

#print axioms B17SlopeTests.sum_pow_succ_both_Ioc

#print axioms B17SlopeTests.sum_pow_succ_sub_add_both_Ioc

#print axioms B17SlopeTests.card_le_sum_pow_both_Ioc

#print axioms B17SlopeTests.sum_pow_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_pow_mono_both_Ioc

#print axioms B17SlopeTests.sum_pow_pos_both_Ioc

#print axioms B17SlopeTests.sum_pow_add_weight_both_Ioc

#print axioms B17SlopeTests.sum_pow_add_const_neither_Ioc

#print axioms B17SlopeTests.sum_pow_succ_neither_Ioc

#print axioms B17SlopeTests.sum_pow_succ_sub_add_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_pow_neither_Ioc

#print axioms B17SlopeTests.sum_pow_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_pow_mono_neither_Ioc

#print axioms B17SlopeTests.sum_pow_pos_neither_Ioc

#print axioms B17SlopeTests.sum_pow_add_weight_neither_Ioc

#print axioms B17SlopeTests.sum_pow_add_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_pow_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_pow_succ_sub_add_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_pow_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_pow_mono_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_pow_pos_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_pow_add_weight_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_pow_add_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_pow_succ_arm1Only_Ioc

#print axioms B17SlopeTests.sum_pow_succ_sub_add_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_pow_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_pow_mono_arm1Only_Ioc

#print axioms B17SlopeTests.sum_pow_pos_arm1Only_Ioc

#print axioms B17SlopeTests.sum_pow_add_weight_arm1Only_Ioc

#print axioms B17SlopeTests.sum_pow_add_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_pow_succ_arm2Only_Ioc

#print axioms B17SlopeTests.sum_pow_succ_sub_add_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_pow_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_pow_mono_arm2Only_Ioc

#print axioms B17SlopeTests.sum_pow_pos_arm2Only_Ioc

#print axioms B17SlopeTests.sum_pow_add_weight_arm2Only_Ioc
