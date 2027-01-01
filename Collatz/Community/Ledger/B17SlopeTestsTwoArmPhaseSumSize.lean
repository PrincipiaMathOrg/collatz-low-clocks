import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumLog

/-!
# B17 slope tests: bit-length sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius, square-root and base-two logarithm
algebra of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the bit-length (`Nat.size`)
identities: domination by the weight sum, exact recovery on
powers of two, monotonicity, the predecessor-power lower
bound, the successor-power upper bound, positivity above
zero, the cardinality-times-bound estimate, and the product
and addition bounds.  Weights `f` are arbitrary; this is
not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: bit-length sum over a phase is at most the
weight sum. -/
theorem sum_size_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.size (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L _ =>
    Nat.size_le.mpr Nat.lt_two_pow_self

/-- Generic: powers of two recover the successor weight
sum under bit length over a phase. -/
theorem sum_size_pow_eq_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.size (2 ^ (f L))) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L + 1) :=
  Finset.sum_congr rfl fun L _ => Nat.size_pow

/-- Generic: bit-length sum over a phase is monotone in
the weight. -/
theorem sum_size_mono_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.size (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.size (g L) :=
  Finset.sum_le_sum fun L hL =>
    Nat.size_le_size (h L hL)

/-- Generic: predecessor power of bit length sum over a
phase is at most the weight sum for positive weights. -/
theorem sum_pow_size_pred_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        2 ^ (Nat.size (f L) - 1)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L hL =>
    Nat.lt_size.mp (by
      have hpos : 0 < Nat.size (f L) :=
        Nat.size_pos.mpr (by have := h L hL; omega)
      omega)

/-- Generic: weight sum over a phase is at most the
predecessor of the power-of-bit-length sum. -/
theorem sum_le_sum_pow_size_pred_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (2 ^ Nat.size (f L) - 1) := by
  apply Finset.sum_le_sum
  intro L _
  have hlt : f L < 2 ^ Nat.size (f L) := by
    by_contra hcon
    push Not at hcon
    have h2 := Nat.size_le_size hcon
    rw [Nat.size_pow] at h2
    omega
  omega

/-- Generic: positive weights have bit-length sum at
least the cardinality over a phase. -/
theorem card_le_sum_size_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.size (f L) := by
  calc (Finset.filter p (Finset.Ioc J K)).card
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
        simp
    _ ≤ ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.size (f L) :=
        Finset.sum_le_sum fun L hL =>
          Nat.size_pos.mpr (by have := h L hL; omega)

/-- Generic: bit-length sum over a phase is at most
cardinality times the bit length of a bound. -/
theorem sum_size_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.size (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card *
        Nat.size M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.size (f L))
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.size M :=
        Finset.sum_le_sum fun L hL =>
          Nat.size_le_size (h L hL)
    _ = (Finset.filter p (Finset.Ioc J K)).card *
          Nat.size M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: bit length of a product sum over a phase
is at most the sum of bit lengths. -/
theorem sum_size_mul_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.size (f L * g L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.size (f L) + Nat.size (g L)) := by
  apply Finset.sum_le_sum
  intro L _
  apply Nat.size_le.mpr
  rw [pow_add]
  have ha : f L < 2 ^ Nat.size (f L) := by
    by_contra hcon
    push Not at hcon
    have h2 := Nat.size_le_size hcon
    rw [Nat.size_pow] at h2
    omega
  have hb : g L < 2 ^ Nat.size (g L) := by
    by_contra hcon
    push Not at hcon
    have h2 := Nat.size_le_size hcon
    rw [Nat.size_pow] at h2
    omega
  rcases Nat.eq_zero_or_pos (f L) with h0 | ha0
  · rw [h0]; simp
  rcases Nat.eq_zero_or_pos (g L) with h0 | hb0
  · rw [h0]; simp
  exact Nat.mul_lt_mul_of_lt_of_le ha hb.le (by positivity)

/-- Generic: bit length of a sum over a phase is at
most the successor of the maximum bit length. -/
theorem sum_size_add_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.size (f L + g L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (max (Nat.size (f L)) (Nat.size (g L)) + 1) := by
  apply Finset.sum_le_sum
  intro L _
  apply Nat.size_le.mpr
  have ha : f L < 2 ^ Nat.size (f L) := by
    by_contra hcon
    push Not at hcon
    have h2 := Nat.size_le_size hcon
    rw [Nat.size_pow] at h2
    omega
  have hb : g L < 2 ^ Nat.size (g L) := by
    by_contra hcon
    push Not at hcon
    have h2 := Nat.size_le_size hcon
    rw [Nat.size_pow] at h2
    omega
  have h1 : 2 ^ Nat.size (f L) ≤
      2 ^ max (Nat.size (f L)) (Nat.size (g L)) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ Nat.size (g L) ≤
      2 ^ max (Nat.size (f L)) (Nat.size (g L)) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ]
  omega


/-- sum_size_le_arm1_Ioc. -/
theorem sum_size_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_size_le_filter_Ioc

/-- sum_size_pow_eq_arm1_Ioc. -/
theorem sum_size_pow_eq_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.size (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + 1) :=
  sum_size_pow_eq_filter_Ioc

/-- sum_size_mono_arm1_Ioc. -/
theorem sum_size_mono_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.size (g L) :=
  sum_size_mono_filter_Ioc h

/-- sum_pow_size_pred_le_arm1_Ioc. -/
theorem sum_pow_size_pred_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.size (f L) - 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_size_pred_le_filter_Ioc h

/-- sum_le_sum_pow_size_pred_arm1_Ioc. -/
theorem sum_le_sum_pow_size_pred_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (2 ^ Nat.size (f L) - 1) :=
  sum_le_sum_pow_size_pred_filter_Ioc

/-- card_le_sum_size_arm1_Ioc. -/
theorem card_le_sum_size_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.size (f L) :=
  card_le_sum_size_filter_Ioc h

/-- sum_size_le_card_mul_arm1_Ioc. -/
theorem sum_size_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * Nat.size M :=
  sum_size_le_card_mul_filter_Ioc h

/-- sum_size_mul_le_arm1_Ioc. -/
theorem sum_size_mul_le_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.size (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.size (f L) + Nat.size (g L)) :=
  sum_size_mul_le_filter_Ioc

/-- sum_size_add_le_arm1_Ioc. -/
theorem sum_size_add_le_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.size (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (max (Nat.size (f L)) (Nat.size (g L)) + 1) :=
  sum_size_add_le_filter_Ioc

/-- sum_size_le_arm2_Ioc. -/
theorem sum_size_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_size_le_filter_Ioc

/-- sum_size_pow_eq_arm2_Ioc. -/
theorem sum_size_pow_eq_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.size (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + 1) :=
  sum_size_pow_eq_filter_Ioc

/-- sum_size_mono_arm2_Ioc. -/
theorem sum_size_mono_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.size (g L) :=
  sum_size_mono_filter_Ioc h

/-- sum_pow_size_pred_le_arm2_Ioc. -/
theorem sum_pow_size_pred_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.size (f L) - 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_size_pred_le_filter_Ioc h

/-- sum_le_sum_pow_size_pred_arm2_Ioc. -/
theorem sum_le_sum_pow_size_pred_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (2 ^ Nat.size (f L) - 1) :=
  sum_le_sum_pow_size_pred_filter_Ioc

/-- card_le_sum_size_arm2_Ioc. -/
theorem card_le_sum_size_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.size (f L) :=
  card_le_sum_size_filter_Ioc h

/-- sum_size_le_card_mul_arm2_Ioc. -/
theorem sum_size_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * Nat.size M :=
  sum_size_le_card_mul_filter_Ioc h

/-- sum_size_mul_le_arm2_Ioc. -/
theorem sum_size_mul_le_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.size (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.size (f L) + Nat.size (g L)) :=
  sum_size_mul_le_filter_Ioc

/-- sum_size_add_le_arm2_Ioc. -/
theorem sum_size_add_le_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.size (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (max (Nat.size (f L)) (Nat.size (g L)) + 1) :=
  sum_size_add_le_filter_Ioc

/-- sum_size_le_either_Ioc. -/
theorem sum_size_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_size_le_filter_Ioc

/-- sum_size_pow_eq_either_Ioc. -/
theorem sum_size_pow_eq_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.size (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) :=
  sum_size_pow_eq_filter_Ioc

/-- sum_size_mono_either_Ioc. -/
theorem sum_size_mono_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.size (g L) :=
  sum_size_mono_filter_Ioc h

/-- sum_pow_size_pred_le_either_Ioc. -/
theorem sum_pow_size_pred_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.size (f L) - 1)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_size_pred_le_filter_Ioc h

/-- sum_le_sum_pow_size_pred_either_Ioc. -/
theorem sum_le_sum_pow_size_pred_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (2 ^ Nat.size (f L) - 1) :=
  sum_le_sum_pow_size_pred_filter_Ioc

/-- card_le_sum_size_either_Ioc. -/
theorem card_le_sum_size_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L) :=
  card_le_sum_size_filter_Ioc h

/-- sum_size_le_card_mul_either_Ioc. -/
theorem sum_size_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * Nat.size M :=
  sum_size_le_card_mul_filter_Ioc h

/-- sum_size_mul_le_either_Ioc. -/
theorem sum_size_mul_le_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.size (f L) + Nat.size (g L)) :=
  sum_size_mul_le_filter_Ioc

/-- sum_size_add_le_either_Ioc. -/
theorem sum_size_add_le_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (max (Nat.size (f L)) (Nat.size (g L)) + 1) :=
  sum_size_add_le_filter_Ioc

/-- sum_size_le_both_Ioc. -/
theorem sum_size_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_size_le_filter_Ioc

/-- sum_size_pow_eq_both_Ioc. -/
theorem sum_size_pow_eq_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.size (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + 1) :=
  sum_size_pow_eq_filter_Ioc

/-- sum_size_mono_both_Ioc. -/
theorem sum_size_mono_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.size (g L) :=
  sum_size_mono_filter_Ioc h

/-- sum_pow_size_pred_le_both_Ioc. -/
theorem sum_pow_size_pred_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.size (f L) - 1)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_size_pred_le_filter_Ioc h

/-- sum_le_sum_pow_size_pred_both_Ioc. -/
theorem sum_le_sum_pow_size_pred_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (2 ^ Nat.size (f L) - 1) :=
  sum_le_sum_pow_size_pred_filter_Ioc

/-- card_le_sum_size_both_Ioc. -/
theorem card_le_sum_size_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.size (f L) :=
  card_le_sum_size_filter_Ioc h

/-- sum_size_le_card_mul_both_Ioc. -/
theorem sum_size_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * Nat.size M :=
  sum_size_le_card_mul_filter_Ioc h

/-- sum_size_mul_le_both_Ioc. -/
theorem sum_size_mul_le_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.size (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.size (f L) + Nat.size (g L)) :=
  sum_size_mul_le_filter_Ioc

/-- sum_size_add_le_both_Ioc. -/
theorem sum_size_add_le_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.size (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (max (Nat.size (f L)) (Nat.size (g L)) + 1) :=
  sum_size_add_le_filter_Ioc

/-- sum_size_le_neither_Ioc. -/
theorem sum_size_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_size_le_filter_Ioc

/-- sum_size_pow_eq_neither_Ioc. -/
theorem sum_size_pow_eq_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.size (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) :=
  sum_size_pow_eq_filter_Ioc

/-- sum_size_mono_neither_Ioc. -/
theorem sum_size_mono_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.size (g L) :=
  sum_size_mono_filter_Ioc h

/-- sum_pow_size_pred_le_neither_Ioc. -/
theorem sum_pow_size_pred_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.size (f L) - 1)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_size_pred_le_filter_Ioc h

/-- sum_le_sum_pow_size_pred_neither_Ioc. -/
theorem sum_le_sum_pow_size_pred_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (2 ^ Nat.size (f L) - 1) :=
  sum_le_sum_pow_size_pred_filter_Ioc

/-- card_le_sum_size_neither_Ioc. -/
theorem card_le_sum_size_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L) :=
  card_le_sum_size_filter_Ioc h

/-- sum_size_le_card_mul_neither_Ioc. -/
theorem sum_size_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * Nat.size M :=
  sum_size_le_card_mul_filter_Ioc h

/-- sum_size_mul_le_neither_Ioc. -/
theorem sum_size_mul_le_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.size (f L) + Nat.size (g L)) :=
  sum_size_mul_le_filter_Ioc

/-- sum_size_add_le_neither_Ioc. -/
theorem sum_size_add_le_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.size (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (max (Nat.size (f L)) (Nat.size (g L)) + 1) :=
  sum_size_add_le_filter_Ioc

/-- sum_size_le_exactlyOne_Ioc. -/
theorem sum_size_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_size_le_filter_Ioc

/-- sum_size_pow_eq_exactlyOne_Ioc. -/
theorem sum_size_pow_eq_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.size (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + 1) :=
  sum_size_pow_eq_filter_Ioc

/-- sum_size_mono_exactlyOne_Ioc. -/
theorem sum_size_mono_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.size (g L) :=
  sum_size_mono_filter_Ioc h

/-- sum_pow_size_pred_le_exactlyOne_Ioc. -/
theorem sum_pow_size_pred_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.size (f L) - 1)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_size_pred_le_filter_Ioc h

/-- sum_le_sum_pow_size_pred_exactlyOne_Ioc. -/
theorem sum_le_sum_pow_size_pred_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (2 ^ Nat.size (f L) - 1) :=
  sum_le_sum_pow_size_pred_filter_Ioc

/-- card_le_sum_size_exactlyOne_Ioc. -/
theorem card_le_sum_size_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.size (f L) :=
  card_le_sum_size_filter_Ioc h

/-- sum_size_le_card_mul_exactlyOne_Ioc. -/
theorem sum_size_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * Nat.size M :=
  sum_size_le_card_mul_filter_Ioc h

/-- sum_size_mul_le_exactlyOne_Ioc. -/
theorem sum_size_mul_le_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.size (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.size (f L) + Nat.size (g L)) :=
  sum_size_mul_le_filter_Ioc

/-- sum_size_add_le_exactlyOne_Ioc. -/
theorem sum_size_add_le_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.size (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (max (Nat.size (f L)) (Nat.size (g L)) + 1) :=
  sum_size_add_le_filter_Ioc

/-- sum_size_le_arm1Only_Ioc. -/
theorem sum_size_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_size_le_filter_Ioc

/-- sum_size_pow_eq_arm1Only_Ioc. -/
theorem sum_size_pow_eq_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) :=
  sum_size_pow_eq_filter_Ioc

/-- sum_size_mono_arm1Only_Ioc. -/
theorem sum_size_mono_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (g L) :=
  sum_size_mono_filter_Ioc h

/-- sum_pow_size_pred_le_arm1Only_Ioc. -/
theorem sum_pow_size_pred_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.size (f L) - 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_size_pred_le_filter_Ioc h

/-- sum_le_sum_pow_size_pred_arm1Only_Ioc. -/
theorem sum_le_sum_pow_size_pred_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ Nat.size (f L) - 1) :=
  sum_le_sum_pow_size_pred_filter_Ioc

/-- card_le_sum_size_arm1Only_Ioc. -/
theorem card_le_sum_size_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L) :=
  card_le_sum_size_filter_Ioc h

/-- sum_size_le_card_mul_arm1Only_Ioc. -/
theorem sum_size_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * Nat.size M :=
  sum_size_le_card_mul_filter_Ioc h

/-- sum_size_mul_le_arm1Only_Ioc. -/
theorem sum_size_mul_le_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.size (f L) + Nat.size (g L)) :=
  sum_size_mul_le_filter_Ioc

/-- sum_size_add_le_arm1Only_Ioc. -/
theorem sum_size_add_le_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (max (Nat.size (f L)) (Nat.size (g L)) + 1) :=
  sum_size_add_le_filter_Ioc

/-- sum_size_le_arm2Only_Ioc. -/
theorem sum_size_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_size_le_filter_Ioc

/-- sum_size_pow_eq_arm2Only_Ioc. -/
theorem sum_size_pow_eq_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) :=
  sum_size_pow_eq_filter_Ioc

/-- sum_size_mono_arm2Only_Ioc. -/
theorem sum_size_mono_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (g L) :=
  sum_size_mono_filter_Ioc h

/-- sum_pow_size_pred_le_arm2Only_Ioc. -/
theorem sum_pow_size_pred_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.size (f L) - 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_size_pred_le_filter_Ioc h

/-- sum_le_sum_pow_size_pred_arm2Only_Ioc. -/
theorem sum_le_sum_pow_size_pred_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ Nat.size (f L) - 1) :=
  sum_le_sum_pow_size_pred_filter_Ioc

/-- card_le_sum_size_arm2Only_Ioc. -/
theorem card_le_sum_size_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L) :=
  card_le_sum_size_filter_Ioc h

/-- sum_size_le_card_mul_arm2Only_Ioc. -/
theorem sum_size_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * Nat.size M :=
  sum_size_le_card_mul_filter_Ioc h

/-- sum_size_mul_le_arm2Only_Ioc. -/
theorem sum_size_mul_le_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.size (f L) + Nat.size (g L)) :=
  sum_size_mul_le_filter_Ioc

/-- sum_size_add_le_arm2Only_Ioc. -/
theorem sum_size_add_le_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.size (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (max (Nat.size (f L)) (Nat.size (g L)) + 1) :=
  sum_size_add_le_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_size_le_filter_Ioc

#print axioms B17SlopeTests.sum_size_pow_eq_filter_Ioc

#print axioms B17SlopeTests.sum_size_mono_filter_Ioc

#print axioms B17SlopeTests.sum_pow_size_pred_le_filter_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_size_pred_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_size_filter_Ioc

#print axioms B17SlopeTests.sum_size_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_size_mul_le_filter_Ioc

#print axioms B17SlopeTests.sum_size_add_le_filter_Ioc

#print axioms B17SlopeTests.sum_size_le_arm1_Ioc

#print axioms B17SlopeTests.sum_size_pow_eq_arm1_Ioc

#print axioms B17SlopeTests.sum_size_mono_arm1_Ioc

#print axioms B17SlopeTests.sum_pow_size_pred_le_arm1_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_size_pred_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_size_arm1_Ioc

#print axioms B17SlopeTests.sum_size_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_size_mul_le_arm1_Ioc

#print axioms B17SlopeTests.sum_size_add_le_arm1_Ioc

#print axioms B17SlopeTests.sum_size_le_arm2_Ioc

#print axioms B17SlopeTests.sum_size_pow_eq_arm2_Ioc

#print axioms B17SlopeTests.sum_size_mono_arm2_Ioc

#print axioms B17SlopeTests.sum_pow_size_pred_le_arm2_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_size_pred_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_size_arm2_Ioc

#print axioms B17SlopeTests.sum_size_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_size_mul_le_arm2_Ioc

#print axioms B17SlopeTests.sum_size_add_le_arm2_Ioc

#print axioms B17SlopeTests.sum_size_le_either_Ioc

#print axioms B17SlopeTests.sum_size_pow_eq_either_Ioc

#print axioms B17SlopeTests.sum_size_mono_either_Ioc

#print axioms B17SlopeTests.sum_pow_size_pred_le_either_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_size_pred_either_Ioc

#print axioms B17SlopeTests.card_le_sum_size_either_Ioc

#print axioms B17SlopeTests.sum_size_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_size_mul_le_either_Ioc

#print axioms B17SlopeTests.sum_size_add_le_either_Ioc

#print axioms B17SlopeTests.sum_size_le_both_Ioc

#print axioms B17SlopeTests.sum_size_pow_eq_both_Ioc

#print axioms B17SlopeTests.sum_size_mono_both_Ioc

#print axioms B17SlopeTests.sum_pow_size_pred_le_both_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_size_pred_both_Ioc

#print axioms B17SlopeTests.card_le_sum_size_both_Ioc

#print axioms B17SlopeTests.sum_size_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_size_mul_le_both_Ioc

#print axioms B17SlopeTests.sum_size_add_le_both_Ioc

#print axioms B17SlopeTests.sum_size_le_neither_Ioc

#print axioms B17SlopeTests.sum_size_pow_eq_neither_Ioc

#print axioms B17SlopeTests.sum_size_mono_neither_Ioc

#print axioms B17SlopeTests.sum_pow_size_pred_le_neither_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_size_pred_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_size_neither_Ioc

#print axioms B17SlopeTests.sum_size_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_size_mul_le_neither_Ioc

#print axioms B17SlopeTests.sum_size_add_le_neither_Ioc

#print axioms B17SlopeTests.sum_size_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_size_pow_eq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_size_mono_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_pow_size_pred_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_size_pred_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_size_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_size_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_size_mul_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_size_add_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_size_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_size_pow_eq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_size_mono_arm1Only_Ioc

#print axioms B17SlopeTests.sum_pow_size_pred_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_size_pred_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_size_arm1Only_Ioc

#print axioms B17SlopeTests.sum_size_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_size_mul_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_size_add_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_size_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_size_pow_eq_arm2Only_Ioc

#print axioms B17SlopeTests.sum_size_mono_arm2Only_Ioc

#print axioms B17SlopeTests.sum_pow_size_pred_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_size_pred_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_size_arm2Only_Ioc

#print axioms B17SlopeTests.sum_size_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_size_mul_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_size_add_le_arm2Only_Ioc
