import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumSqrt

/-!
# B17 slope tests: base-two logarithm sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius and square-root algebra of arbitrary
nonnegative weights over each arm phase in a horizon window.
Here are the base-two logarithm identities: domination by
the weight sum, exact recovery on powers of two,
monotonicity, the power-of-logarithm lower bound, the
successor-power upper bound, positivity above one, the
cardinality-times-bound estimate, and the product bounds.
Weights `f` are arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: logarithm sum over a phase is at most the
weight sum. -/
theorem sum_log_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.log 2 (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L _ => Nat.log_le_self 2 (f L)

/-- Generic: powers of two recover the weight sum under
base-two logarithms over a phase. -/
theorem sum_log_pow_eq_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.log 2 (2 ^ (f L))) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_congr rfl fun L _ => Nat.log_pow (by norm_num) (f L)

/-- Generic: logarithm sum over a phase is monotone in
the weight. -/
theorem sum_log_mono_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.log 2 (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.log 2 (g L) :=
  Finset.sum_le_sum fun L hL =>
    Nat.log_mono_right (h L hL)

/-- Generic: power-of-logarithm sum over a phase is at
most the weight sum for positive weights. -/
theorem sum_pow_log_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        2 ^ Nat.log 2 (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L hL =>
    Nat.pow_log_le_self 2 (by have := h L hL; omega)

/-- Generic: weight sum over a phase is at most the
successor power-of-logarithm sum. -/
theorem sum_le_sum_pow_log_succ_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        2 ^ (Nat.log 2 (f L) + 1) :=
  Finset.sum_le_sum fun L _ =>
    le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (f L))

/-- Generic: weights at least two have logarithm sum at
least the cardinality over a phase. -/
theorem card_le_sum_log_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      2 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.log 2 (f L) := by
  calc (Finset.filter p (Finset.Ioc J K)).card
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
        simp
    _ ≤ ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.log 2 (f L) :=
        Finset.sum_le_sum fun L hL =>
          Nat.log_pos (by norm_num) (h L hL)

/-- Generic: bounded weights have logarithm sum at most
cardinality times the logarithm of the bound over a
phase. -/
theorem sum_log_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.log 2 (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card *
        Nat.log 2 M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.log 2 (f L))
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.log 2 M :=
        Finset.sum_le_sum fun L hL =>
          Nat.log_mono_right (h L hL)
    _ = (Finset.filter p (Finset.Ioc J K)).card *
          Nat.log 2 M := by
        simp [Finset.sum_const, smul_eq_mul]

/-- Generic: logarithm of a product sum over a phase is
at most the sum of logarithms plus cardinality. -/
theorem sum_log_mul_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.log 2 (f L * g L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.log 2 (f L) + Nat.log 2 (g L) + 1) := by
  apply Finset.sum_le_sum
  intro L _
  by_cases hf : f L = 0
  · simp [hf]
  by_cases hg : g L = 0
  · simp [hg]
  have h1 : f L * g L <
      2 ^ (Nat.log 2 (f L) + Nat.log 2 (g L) + 2) := by
    have ha := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (f L)
    have hb := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (g L)
    calc f L * g L
        < 2 ^ (Nat.log 2 (f L) + 1) *
            2 ^ (Nat.log 2 (g L) + 1) :=
          Nat.mul_lt_mul'' ha hb
      _ = 2 ^ (Nat.log 2 (f L) + Nat.log 2 (g L) + 2) := by
          rw [← pow_add]; congr 1; omega
  by_contra hc
  push Not at hc
  have hpow : 2 ^ (Nat.log 2 (f L) + Nat.log 2 (g L) + 2) ≤
      2 ^ Nat.log 2 (f L * g L) :=
    Nat.pow_le_pow_right (by norm_num) hc
  have hle := Nat.pow_log_le_self 2 (Nat.mul_ne_zero hf hg)
  omega

/-- Generic: sum of logarithms over a phase is at most
the logarithm of the product sum for positive weights. -/
theorem sum_add_log_le_sum_log_mul_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L)
    (hg : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.log 2 (f L) + Nat.log 2 (g L))) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.log 2 (f L * g L) := by
  apply Finset.sum_le_sum
  intro L hL
  have h1 : 2 ^ (Nat.log 2 (f L) + Nat.log 2 (g L)) ≤
      f L * g L := by
    rw [pow_add]
    exact Nat.mul_le_mul
      (Nat.pow_log_le_self 2 (by have := hf L hL; omega))
      (Nat.pow_log_le_self 2 (by have := hg L hL; omega))
  exact Nat.le_log_of_pow_le (by norm_num) h1


/-- sum_log_le_arm1_Ioc. -/
theorem sum_log_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_le_filter_Ioc

/-- sum_log_pow_eq_arm1_Ioc. -/
theorem sum_log_pow_eq_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_pow_eq_filter_Ioc

/-- sum_log_mono_arm1_Ioc. -/
theorem sum_log_mono_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (g L) :=
  sum_log_mono_filter_Ioc h

/-- sum_pow_log_le_arm1_Ioc. -/
theorem sum_pow_log_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ^ Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_log_le_filter_Ioc h

/-- sum_le_sum_pow_log_succ_arm1_Ioc. -/
theorem sum_le_sum_pow_log_succ_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.log 2 (f L) + 1) :=
  sum_le_sum_pow_log_succ_filter_Ioc

/-- card_le_sum_log_arm1_Ioc. -/
theorem card_le_sum_log_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L) :=
  card_le_sum_log_filter_Ioc h

/-- sum_log_le_card_mul_arm1_Ioc. -/
theorem sum_log_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * Nat.log 2 M :=
  sum_log_le_card_mul_filter_Ioc h

/-- sum_log_mul_le_arm1_Ioc. -/
theorem sum_log_mul_le_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L) + 1) :=
  sum_log_mul_le_filter_Ioc

/-- sum_add_log_le_sum_log_mul_arm1_Ioc. -/
theorem sum_add_log_le_sum_log_mul_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) (hg : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L))) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L) :=
  sum_add_log_le_sum_log_mul_filter_Ioc hf hg

/-- sum_log_le_arm2_Ioc. -/
theorem sum_log_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_le_filter_Ioc

/-- sum_log_pow_eq_arm2_Ioc. -/
theorem sum_log_pow_eq_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_pow_eq_filter_Ioc

/-- sum_log_mono_arm2_Ioc. -/
theorem sum_log_mono_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (g L) :=
  sum_log_mono_filter_Ioc h

/-- sum_pow_log_le_arm2_Ioc. -/
theorem sum_pow_log_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ^ Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_log_le_filter_Ioc h

/-- sum_le_sum_pow_log_succ_arm2_Ioc. -/
theorem sum_le_sum_pow_log_succ_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.log 2 (f L) + 1) :=
  sum_le_sum_pow_log_succ_filter_Ioc

/-- card_le_sum_log_arm2_Ioc. -/
theorem card_le_sum_log_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L) :=
  card_le_sum_log_filter_Ioc h

/-- sum_log_le_card_mul_arm2_Ioc. -/
theorem sum_log_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * Nat.log 2 M :=
  sum_log_le_card_mul_filter_Ioc h

/-- sum_log_mul_le_arm2_Ioc. -/
theorem sum_log_mul_le_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L) + 1) :=
  sum_log_mul_le_filter_Ioc

/-- sum_add_log_le_sum_log_mul_arm2_Ioc. -/
theorem sum_add_log_le_sum_log_mul_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) (hg : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L))) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L) :=
  sum_add_log_le_sum_log_mul_filter_Ioc hf hg

/-- sum_log_le_either_Ioc. -/
theorem sum_log_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_le_filter_Ioc

/-- sum_log_pow_eq_either_Ioc. -/
theorem sum_log_pow_eq_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_pow_eq_filter_Ioc

/-- sum_log_mono_either_Ioc. -/
theorem sum_log_mono_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (g L) :=
  sum_log_mono_filter_Ioc h

/-- sum_pow_log_le_either_Ioc. -/
theorem sum_pow_log_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ^ Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_log_le_filter_Ioc h

/-- sum_le_sum_pow_log_succ_either_Ioc. -/
theorem sum_le_sum_pow_log_succ_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.log 2 (f L) + 1) :=
  sum_le_sum_pow_log_succ_filter_Ioc

/-- card_le_sum_log_either_Ioc. -/
theorem card_le_sum_log_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L) :=
  card_le_sum_log_filter_Ioc h

/-- sum_log_le_card_mul_either_Ioc. -/
theorem sum_log_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * Nat.log 2 M :=
  sum_log_le_card_mul_filter_Ioc h

/-- sum_log_mul_le_either_Ioc. -/
theorem sum_log_mul_le_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L) + 1) :=
  sum_log_mul_le_filter_Ioc

/-- sum_add_log_le_sum_log_mul_either_Ioc. -/
theorem sum_add_log_le_sum_log_mul_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) (hg : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L))) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L) :=
  sum_add_log_le_sum_log_mul_filter_Ioc hf hg

/-- sum_log_le_both_Ioc. -/
theorem sum_log_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_le_filter_Ioc

/-- sum_log_pow_eq_both_Ioc. -/
theorem sum_log_pow_eq_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_pow_eq_filter_Ioc

/-- sum_log_mono_both_Ioc. -/
theorem sum_log_mono_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (g L) :=
  sum_log_mono_filter_Ioc h

/-- sum_pow_log_le_both_Ioc. -/
theorem sum_pow_log_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ^ Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_log_le_filter_Ioc h

/-- sum_le_sum_pow_log_succ_both_Ioc. -/
theorem sum_le_sum_pow_log_succ_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.log 2 (f L) + 1) :=
  sum_le_sum_pow_log_succ_filter_Ioc

/-- card_le_sum_log_both_Ioc. -/
theorem card_le_sum_log_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L) :=
  card_le_sum_log_filter_Ioc h

/-- sum_log_le_card_mul_both_Ioc. -/
theorem sum_log_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * Nat.log 2 M :=
  sum_log_le_card_mul_filter_Ioc h

/-- sum_log_mul_le_both_Ioc. -/
theorem sum_log_mul_le_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L) + 1) :=
  sum_log_mul_le_filter_Ioc

/-- sum_add_log_le_sum_log_mul_both_Ioc. -/
theorem sum_add_log_le_sum_log_mul_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) (hg : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L))) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L) :=
  sum_add_log_le_sum_log_mul_filter_Ioc hf hg

/-- sum_log_le_neither_Ioc. -/
theorem sum_log_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_le_filter_Ioc

/-- sum_log_pow_eq_neither_Ioc. -/
theorem sum_log_pow_eq_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_pow_eq_filter_Ioc

/-- sum_log_mono_neither_Ioc. -/
theorem sum_log_mono_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (g L) :=
  sum_log_mono_filter_Ioc h

/-- sum_pow_log_le_neither_Ioc. -/
theorem sum_pow_log_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ^ Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_log_le_filter_Ioc h

/-- sum_le_sum_pow_log_succ_neither_Ioc. -/
theorem sum_le_sum_pow_log_succ_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.log 2 (f L) + 1) :=
  sum_le_sum_pow_log_succ_filter_Ioc

/-- card_le_sum_log_neither_Ioc. -/
theorem card_le_sum_log_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L) :=
  card_le_sum_log_filter_Ioc h

/-- sum_log_le_card_mul_neither_Ioc. -/
theorem sum_log_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * Nat.log 2 M :=
  sum_log_le_card_mul_filter_Ioc h

/-- sum_log_mul_le_neither_Ioc. -/
theorem sum_log_mul_le_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L) + 1) :=
  sum_log_mul_le_filter_Ioc

/-- sum_add_log_le_sum_log_mul_neither_Ioc. -/
theorem sum_add_log_le_sum_log_mul_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) (hg : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L))) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L) :=
  sum_add_log_le_sum_log_mul_filter_Ioc hf hg

/-- sum_log_le_exactlyOne_Ioc. -/
theorem sum_log_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_le_filter_Ioc

/-- sum_log_pow_eq_exactlyOne_Ioc. -/
theorem sum_log_pow_eq_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_pow_eq_filter_Ioc

/-- sum_log_mono_exactlyOne_Ioc. -/
theorem sum_log_mono_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (g L) :=
  sum_log_mono_filter_Ioc h

/-- sum_pow_log_le_exactlyOne_Ioc. -/
theorem sum_pow_log_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ^ Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_log_le_filter_Ioc h

/-- sum_le_sum_pow_log_succ_exactlyOne_Ioc. -/
theorem sum_le_sum_pow_log_succ_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.log 2 (f L) + 1) :=
  sum_le_sum_pow_log_succ_filter_Ioc

/-- card_le_sum_log_exactlyOne_Ioc. -/
theorem card_le_sum_log_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L) :=
  card_le_sum_log_filter_Ioc h

/-- sum_log_le_card_mul_exactlyOne_Ioc. -/
theorem sum_log_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * Nat.log 2 M :=
  sum_log_le_card_mul_filter_Ioc h

/-- sum_log_mul_le_exactlyOne_Ioc. -/
theorem sum_log_mul_le_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L) + 1) :=
  sum_log_mul_le_filter_Ioc

/-- sum_add_log_le_sum_log_mul_exactlyOne_Ioc. -/
theorem sum_add_log_le_sum_log_mul_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) (hg : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L))) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L) :=
  sum_add_log_le_sum_log_mul_filter_Ioc hf hg

/-- sum_log_le_arm1Only_Ioc. -/
theorem sum_log_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_le_filter_Ioc

/-- sum_log_pow_eq_arm1Only_Ioc. -/
theorem sum_log_pow_eq_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_pow_eq_filter_Ioc

/-- sum_log_mono_arm1Only_Ioc. -/
theorem sum_log_mono_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (g L) :=
  sum_log_mono_filter_Ioc h

/-- sum_pow_log_le_arm1Only_Ioc. -/
theorem sum_pow_log_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_log_le_filter_Ioc h

/-- sum_le_sum_pow_log_succ_arm1Only_Ioc. -/
theorem sum_le_sum_pow_log_succ_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.log 2 (f L) + 1) :=
  sum_le_sum_pow_log_succ_filter_Ioc

/-- card_le_sum_log_arm1Only_Ioc. -/
theorem card_le_sum_log_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L) :=
  card_le_sum_log_filter_Ioc h

/-- sum_log_le_card_mul_arm1Only_Ioc. -/
theorem sum_log_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * Nat.log 2 M :=
  sum_log_le_card_mul_filter_Ioc h

/-- sum_log_mul_le_arm1Only_Ioc. -/
theorem sum_log_mul_le_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L) + 1) :=
  sum_log_mul_le_filter_Ioc

/-- sum_add_log_le_sum_log_mul_arm1Only_Ioc. -/
theorem sum_add_log_le_sum_log_mul_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) (hg : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L))) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L) :=
  sum_add_log_le_sum_log_mul_filter_Ioc hf hg

/-- sum_log_le_arm2Only_Ioc. -/
theorem sum_log_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_le_filter_Ioc

/-- sum_log_pow_eq_arm2Only_Ioc. -/
theorem sum_log_pow_eq_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (2 ^ (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_log_pow_eq_filter_Ioc

/-- sum_log_mono_arm2Only_Ioc. -/
theorem sum_log_mono_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (g L) :=
  sum_log_mono_filter_Ioc h

/-- sum_pow_log_le_arm2Only_Ioc. -/
theorem sum_pow_log_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ Nat.log 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_pow_log_le_filter_Ioc h

/-- sum_le_sum_pow_log_succ_arm2Only_Ioc. -/
theorem sum_le_sum_pow_log_succ_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (Nat.log 2 (f L) + 1) :=
  sum_le_sum_pow_log_succ_filter_Ioc

/-- card_le_sum_log_arm2Only_Ioc. -/
theorem card_le_sum_log_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L) :=
  card_le_sum_log_filter_Ioc h

/-- sum_log_le_card_mul_arm2Only_Ioc. -/
theorem sum_log_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * Nat.log 2 M :=
  sum_log_le_card_mul_filter_Ioc h

/-- sum_log_mul_le_arm2Only_Ioc. -/
theorem sum_log_mul_le_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L) + 1) :=
  sum_log_mul_le_filter_Ioc

/-- sum_add_log_le_sum_log_mul_arm2Only_Ioc. -/
theorem sum_add_log_le_sum_log_mul_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) (hg : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.log 2 (f L) + Nat.log 2 (g L))) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.log 2 (f L * g L) :=
  sum_add_log_le_sum_log_mul_filter_Ioc hf hg


end B17SlopeTests

#print axioms B17SlopeTests.sum_log_le_filter_Ioc

#print axioms B17SlopeTests.sum_log_pow_eq_filter_Ioc

#print axioms B17SlopeTests.sum_log_mono_filter_Ioc

#print axioms B17SlopeTests.sum_pow_log_le_filter_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_log_succ_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_log_filter_Ioc

#print axioms B17SlopeTests.sum_log_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_log_mul_le_filter_Ioc

#print axioms B17SlopeTests.sum_add_log_le_sum_log_mul_filter_Ioc

#print axioms B17SlopeTests.sum_log_le_arm1_Ioc

#print axioms B17SlopeTests.sum_log_pow_eq_arm1_Ioc

#print axioms B17SlopeTests.sum_log_mono_arm1_Ioc

#print axioms B17SlopeTests.sum_pow_log_le_arm1_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_log_succ_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_log_arm1_Ioc

#print axioms B17SlopeTests.sum_log_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_log_mul_le_arm1_Ioc

#print axioms B17SlopeTests.sum_add_log_le_sum_log_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_log_le_arm2_Ioc

#print axioms B17SlopeTests.sum_log_pow_eq_arm2_Ioc

#print axioms B17SlopeTests.sum_log_mono_arm2_Ioc

#print axioms B17SlopeTests.sum_pow_log_le_arm2_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_log_succ_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_log_arm2_Ioc

#print axioms B17SlopeTests.sum_log_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_log_mul_le_arm2_Ioc

#print axioms B17SlopeTests.sum_add_log_le_sum_log_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_log_le_either_Ioc

#print axioms B17SlopeTests.sum_log_pow_eq_either_Ioc

#print axioms B17SlopeTests.sum_log_mono_either_Ioc

#print axioms B17SlopeTests.sum_pow_log_le_either_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_log_succ_either_Ioc

#print axioms B17SlopeTests.card_le_sum_log_either_Ioc

#print axioms B17SlopeTests.sum_log_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_log_mul_le_either_Ioc

#print axioms B17SlopeTests.sum_add_log_le_sum_log_mul_either_Ioc

#print axioms B17SlopeTests.sum_log_le_both_Ioc

#print axioms B17SlopeTests.sum_log_pow_eq_both_Ioc

#print axioms B17SlopeTests.sum_log_mono_both_Ioc

#print axioms B17SlopeTests.sum_pow_log_le_both_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_log_succ_both_Ioc

#print axioms B17SlopeTests.card_le_sum_log_both_Ioc

#print axioms B17SlopeTests.sum_log_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_log_mul_le_both_Ioc

#print axioms B17SlopeTests.sum_add_log_le_sum_log_mul_both_Ioc

#print axioms B17SlopeTests.sum_log_le_neither_Ioc

#print axioms B17SlopeTests.sum_log_pow_eq_neither_Ioc

#print axioms B17SlopeTests.sum_log_mono_neither_Ioc

#print axioms B17SlopeTests.sum_pow_log_le_neither_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_log_succ_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_log_neither_Ioc

#print axioms B17SlopeTests.sum_log_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_log_mul_le_neither_Ioc

#print axioms B17SlopeTests.sum_add_log_le_sum_log_mul_neither_Ioc

#print axioms B17SlopeTests.sum_log_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_log_pow_eq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_log_mono_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_pow_log_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_log_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_log_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_log_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_log_mul_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_add_log_le_sum_log_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_log_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_log_pow_eq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_log_mono_arm1Only_Ioc

#print axioms B17SlopeTests.sum_pow_log_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_log_succ_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_log_arm1Only_Ioc

#print axioms B17SlopeTests.sum_log_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_log_mul_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_add_log_le_sum_log_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_log_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_log_pow_eq_arm2Only_Ioc

#print axioms B17SlopeTests.sum_log_mono_arm2Only_Ioc

#print axioms B17SlopeTests.sum_pow_log_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_le_sum_pow_log_succ_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_log_arm2Only_Ioc

#print axioms B17SlopeTests.sum_log_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_log_mul_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_add_log_le_sum_log_mul_arm2Only_Ioc
