import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumMobius

/-!
# B17 slope tests: square-root sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum and Möbius algebra of arbitrary nonnegative
weights over each arm phase in a horizon window.  Here are
the square-root identities: domination by the weight sum,
the squared-root and successor-square bounds, monotonicity,
positivity, exact recovery on squared weights, subadditivity,
the cardinality-times-bound estimate, and the root-times-root
bound.  Weights `f` are arbitrary; this is not another fixed
moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: square-root sum over a phase is at most the
weight sum. -/
theorem sum_sqrt_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.sqrt (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L _ => Nat.sqrt_le_self (f L)

/-- Generic: squared square-root sum over a phase is at
most the weight sum. -/
theorem sum_sqrt_sq_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.sqrt (f L)) ^ 2) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L _ => Nat.sqrt_le' (f L)

/-- Generic: weight sum plus cardinality is at most the
successor-square-root square sum over a phase. -/
theorem sum_add_card_le_sum_sqrt_succ_sq_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) +
        (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.sqrt (f L) + 1) ^ 2 := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) +
          (Finset.filter p (Finset.Ioc J K)).card
      = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (f L + 1) := by
          rw [Finset.sum_add_distrib]
          simp
    _ ≤ ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (Nat.sqrt (f L) + 1) ^ 2 :=
        Finset.sum_le_sum fun L _ => by
          have h := Nat.lt_succ_sqrt (f L)
          have h2 : (Nat.sqrt (f L) + 1) ^ 2 =
              Nat.succ (Nat.sqrt (f L)) *
                Nat.succ (Nat.sqrt (f L)) := by
              rw [Nat.succ_eq_add_one]; ring
          omega

/-- Generic: square-root sum over a phase is monotone in
the weight. -/
theorem sum_sqrt_mono_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.sqrt (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.sqrt (g L) :=
  Finset.sum_le_sum fun L hL =>
    Nat.sqrt_le_sqrt (h L hL)

/-- Generic: positive weights have square-root sum at
least the cardinality over a phase. -/
theorem card_le_sum_sqrt_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.sqrt (f L) := by
  calc (Finset.filter p (Finset.Ioc J K)).card
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
        simp
    _ ≤ ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.sqrt (f L) :=
        Finset.sum_le_sum fun L hL =>
          Nat.sqrt_pos.mpr (h L hL)

/-- Generic: squared weights recover the weight sum under
square roots over a phase. -/
theorem sum_sqrt_sq_eq_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.sqrt ((f L) ^ 2)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_congr rfl fun L _ =>
    Nat.sqrt_eq' (f L)

/-- Generic: square root of a sum of weights is subadditive
over a phase. -/
theorem sum_sqrt_add_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.sqrt (f L + g L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.sqrt (f L) + Nat.sqrt (g L)) :=
  Finset.sum_le_sum fun L _ => by
    have h : Nat.sqrt (f L + g L) <
        Nat.sqrt (f L) + Nat.sqrt (g L) + 1 := by
      rw [Nat.sqrt_lt]
      have ha := Nat.lt_succ_sqrt (f L)
      have hb := Nat.lt_succ_sqrt (g L)
      nlinarith [ha, hb]
    omega

/-- Generic: bounded weights have square-root sum at most
cardinality times the root of the bound over a phase. -/
theorem sum_sqrt_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.sqrt (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card *
        Nat.sqrt M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.sqrt (f L))
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.sqrt M :=
        Finset.sum_le_sum fun L hL =>
          Nat.sqrt_le_sqrt (h L hL)
    _ = (Finset.filter p (Finset.Ioc J K)).card *
          Nat.sqrt M := by
        simp [Finset.sum_const, smul_eq_mul]

/-- Generic: root-times-root sum over a phase is at most
the weight sum. -/
theorem sum_sqrt_mul_self_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.sqrt (f L) * Nat.sqrt (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L _ =>
    Nat.sqrt_le (f L)


/-- sum_sqrt_le_arm1_Ioc. -/
theorem sum_sqrt_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_le_filter_Ioc

/-- sum_sqrt_sq_le_arm1_Ioc. -/
theorem sum_sqrt_sq_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L)) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_le_filter_Ioc

/-- sum_add_card_le_sum_sqrt_succ_sq_arm1_Ioc. -/
theorem sum_add_card_le_sum_sqrt_succ_sq_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + 1) ^ 2 :=
  sum_add_card_le_sum_sqrt_succ_sq_filter_Ioc

/-- sum_sqrt_mono_arm1_Ioc. -/
theorem sum_sqrt_mono_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (g L) :=
  sum_sqrt_mono_filter_Ioc h

/-- card_le_sum_sqrt_arm1_Ioc. -/
theorem card_le_sum_sqrt_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) :=
  card_le_sum_sqrt_filter_Ioc h

/-- sum_sqrt_sq_eq_arm1_Ioc. -/
theorem sum_sqrt_sq_eq_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.sqrt ((f L) ^ 2)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_eq_filter_Ioc

/-- sum_sqrt_add_le_arm1_Ioc. -/
theorem sum_sqrt_add_le_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + Nat.sqrt (g L)) :=
  sum_sqrt_add_le_filter_Ioc

/-- sum_sqrt_le_card_mul_arm1_Ioc. -/
theorem sum_sqrt_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * Nat.sqrt M :=
  sum_sqrt_le_card_mul_filter_Ioc h

/-- sum_sqrt_mul_self_le_arm1_Ioc. -/
theorem sum_sqrt_mul_self_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) * Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_mul_self_le_filter_Ioc

/-- sum_sqrt_le_arm2_Ioc. -/
theorem sum_sqrt_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_le_filter_Ioc

/-- sum_sqrt_sq_le_arm2_Ioc. -/
theorem sum_sqrt_sq_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L)) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_le_filter_Ioc

/-- sum_add_card_le_sum_sqrt_succ_sq_arm2_Ioc. -/
theorem sum_add_card_le_sum_sqrt_succ_sq_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + 1) ^ 2 :=
  sum_add_card_le_sum_sqrt_succ_sq_filter_Ioc

/-- sum_sqrt_mono_arm2_Ioc. -/
theorem sum_sqrt_mono_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (g L) :=
  sum_sqrt_mono_filter_Ioc h

/-- card_le_sum_sqrt_arm2_Ioc. -/
theorem card_le_sum_sqrt_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) :=
  card_le_sum_sqrt_filter_Ioc h

/-- sum_sqrt_sq_eq_arm2_Ioc. -/
theorem sum_sqrt_sq_eq_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.sqrt ((f L) ^ 2)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_eq_filter_Ioc

/-- sum_sqrt_add_le_arm2_Ioc. -/
theorem sum_sqrt_add_le_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + Nat.sqrt (g L)) :=
  sum_sqrt_add_le_filter_Ioc

/-- sum_sqrt_le_card_mul_arm2_Ioc. -/
theorem sum_sqrt_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * Nat.sqrt M :=
  sum_sqrt_le_card_mul_filter_Ioc h

/-- sum_sqrt_mul_self_le_arm2_Ioc. -/
theorem sum_sqrt_mul_self_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) * Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_mul_self_le_filter_Ioc

/-- sum_sqrt_le_either_Ioc. -/
theorem sum_sqrt_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_le_filter_Ioc

/-- sum_sqrt_sq_le_either_Ioc. -/
theorem sum_sqrt_sq_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L)) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_le_filter_Ioc

/-- sum_add_card_le_sum_sqrt_succ_sq_either_Ioc. -/
theorem sum_add_card_le_sum_sqrt_succ_sq_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + 1) ^ 2 :=
  sum_add_card_le_sum_sqrt_succ_sq_filter_Ioc

/-- sum_sqrt_mono_either_Ioc. -/
theorem sum_sqrt_mono_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (g L) :=
  sum_sqrt_mono_filter_Ioc h

/-- card_le_sum_sqrt_either_Ioc. -/
theorem card_le_sum_sqrt_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) :=
  card_le_sum_sqrt_filter_Ioc h

/-- sum_sqrt_sq_eq_either_Ioc. -/
theorem sum_sqrt_sq_eq_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt ((f L) ^ 2)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_eq_filter_Ioc

/-- sum_sqrt_add_le_either_Ioc. -/
theorem sum_sqrt_add_le_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + Nat.sqrt (g L)) :=
  sum_sqrt_add_le_filter_Ioc

/-- sum_sqrt_le_card_mul_either_Ioc. -/
theorem sum_sqrt_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * Nat.sqrt M :=
  sum_sqrt_le_card_mul_filter_Ioc h

/-- sum_sqrt_mul_self_le_either_Ioc. -/
theorem sum_sqrt_mul_self_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) * Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_mul_self_le_filter_Ioc

/-- sum_sqrt_le_both_Ioc. -/
theorem sum_sqrt_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_le_filter_Ioc

/-- sum_sqrt_sq_le_both_Ioc. -/
theorem sum_sqrt_sq_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L)) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_le_filter_Ioc

/-- sum_add_card_le_sum_sqrt_succ_sq_both_Ioc. -/
theorem sum_add_card_le_sum_sqrt_succ_sq_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + 1) ^ 2 :=
  sum_add_card_le_sum_sqrt_succ_sq_filter_Ioc

/-- sum_sqrt_mono_both_Ioc. -/
theorem sum_sqrt_mono_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (g L) :=
  sum_sqrt_mono_filter_Ioc h

/-- card_le_sum_sqrt_both_Ioc. -/
theorem card_le_sum_sqrt_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) :=
  card_le_sum_sqrt_filter_Ioc h

/-- sum_sqrt_sq_eq_both_Ioc. -/
theorem sum_sqrt_sq_eq_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.sqrt ((f L) ^ 2)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_eq_filter_Ioc

/-- sum_sqrt_add_le_both_Ioc. -/
theorem sum_sqrt_add_le_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + Nat.sqrt (g L)) :=
  sum_sqrt_add_le_filter_Ioc

/-- sum_sqrt_le_card_mul_both_Ioc. -/
theorem sum_sqrt_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * Nat.sqrt M :=
  sum_sqrt_le_card_mul_filter_Ioc h

/-- sum_sqrt_mul_self_le_both_Ioc. -/
theorem sum_sqrt_mul_self_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) * Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_mul_self_le_filter_Ioc

/-- sum_sqrt_le_neither_Ioc. -/
theorem sum_sqrt_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_le_filter_Ioc

/-- sum_sqrt_sq_le_neither_Ioc. -/
theorem sum_sqrt_sq_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L)) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_le_filter_Ioc

/-- sum_add_card_le_sum_sqrt_succ_sq_neither_Ioc. -/
theorem sum_add_card_le_sum_sqrt_succ_sq_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + 1) ^ 2 :=
  sum_add_card_le_sum_sqrt_succ_sq_filter_Ioc

/-- sum_sqrt_mono_neither_Ioc. -/
theorem sum_sqrt_mono_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (g L) :=
  sum_sqrt_mono_filter_Ioc h

/-- card_le_sum_sqrt_neither_Ioc. -/
theorem card_le_sum_sqrt_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) :=
  card_le_sum_sqrt_filter_Ioc h

/-- sum_sqrt_sq_eq_neither_Ioc. -/
theorem sum_sqrt_sq_eq_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt ((f L) ^ 2)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_eq_filter_Ioc

/-- sum_sqrt_add_le_neither_Ioc. -/
theorem sum_sqrt_add_le_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + Nat.sqrt (g L)) :=
  sum_sqrt_add_le_filter_Ioc

/-- sum_sqrt_le_card_mul_neither_Ioc. -/
theorem sum_sqrt_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * Nat.sqrt M :=
  sum_sqrt_le_card_mul_filter_Ioc h

/-- sum_sqrt_mul_self_le_neither_Ioc. -/
theorem sum_sqrt_mul_self_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) * Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_mul_self_le_filter_Ioc

/-- sum_sqrt_le_exactlyOne_Ioc. -/
theorem sum_sqrt_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_le_filter_Ioc

/-- sum_sqrt_sq_le_exactlyOne_Ioc. -/
theorem sum_sqrt_sq_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L)) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_le_filter_Ioc

/-- sum_add_card_le_sum_sqrt_succ_sq_exactlyOne_Ioc. -/
theorem sum_add_card_le_sum_sqrt_succ_sq_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + 1) ^ 2 :=
  sum_add_card_le_sum_sqrt_succ_sq_filter_Ioc

/-- sum_sqrt_mono_exactlyOne_Ioc. -/
theorem sum_sqrt_mono_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (g L) :=
  sum_sqrt_mono_filter_Ioc h

/-- card_le_sum_sqrt_exactlyOne_Ioc. -/
theorem card_le_sum_sqrt_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) :=
  card_le_sum_sqrt_filter_Ioc h

/-- sum_sqrt_sq_eq_exactlyOne_Ioc. -/
theorem sum_sqrt_sq_eq_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.sqrt ((f L) ^ 2)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_eq_filter_Ioc

/-- sum_sqrt_add_le_exactlyOne_Ioc. -/
theorem sum_sqrt_add_le_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + Nat.sqrt (g L)) :=
  sum_sqrt_add_le_filter_Ioc

/-- sum_sqrt_le_card_mul_exactlyOne_Ioc. -/
theorem sum_sqrt_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * Nat.sqrt M :=
  sum_sqrt_le_card_mul_filter_Ioc h

/-- sum_sqrt_mul_self_le_exactlyOne_Ioc. -/
theorem sum_sqrt_mul_self_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) * Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_mul_self_le_filter_Ioc

/-- sum_sqrt_le_arm1Only_Ioc. -/
theorem sum_sqrt_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_le_filter_Ioc

/-- sum_sqrt_sq_le_arm1Only_Ioc. -/
theorem sum_sqrt_sq_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L)) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_le_filter_Ioc

/-- sum_add_card_le_sum_sqrt_succ_sq_arm1Only_Ioc. -/
theorem sum_add_card_le_sum_sqrt_succ_sq_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + 1) ^ 2 :=
  sum_add_card_le_sum_sqrt_succ_sq_filter_Ioc

/-- sum_sqrt_mono_arm1Only_Ioc. -/
theorem sum_sqrt_mono_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (g L) :=
  sum_sqrt_mono_filter_Ioc h

/-- card_le_sum_sqrt_arm1Only_Ioc. -/
theorem card_le_sum_sqrt_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) :=
  card_le_sum_sqrt_filter_Ioc h

/-- sum_sqrt_sq_eq_arm1Only_Ioc. -/
theorem sum_sqrt_sq_eq_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt ((f L) ^ 2)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_eq_filter_Ioc

/-- sum_sqrt_add_le_arm1Only_Ioc. -/
theorem sum_sqrt_add_le_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + Nat.sqrt (g L)) :=
  sum_sqrt_add_le_filter_Ioc

/-- sum_sqrt_le_card_mul_arm1Only_Ioc. -/
theorem sum_sqrt_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * Nat.sqrt M :=
  sum_sqrt_le_card_mul_filter_Ioc h

/-- sum_sqrt_mul_self_le_arm1Only_Ioc. -/
theorem sum_sqrt_mul_self_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) * Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_mul_self_le_filter_Ioc

/-- sum_sqrt_le_arm2Only_Ioc. -/
theorem sum_sqrt_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_le_filter_Ioc

/-- sum_sqrt_sq_le_arm2Only_Ioc. -/
theorem sum_sqrt_sq_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L)) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_le_filter_Ioc

/-- sum_add_card_le_sum_sqrt_succ_sq_arm2Only_Ioc. -/
theorem sum_add_card_le_sum_sqrt_succ_sq_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + 1) ^ 2 :=
  sum_add_card_le_sum_sqrt_succ_sq_filter_Ioc

/-- sum_sqrt_mono_arm2Only_Ioc. -/
theorem sum_sqrt_mono_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (g L) :=
  sum_sqrt_mono_filter_Ioc h

/-- card_le_sum_sqrt_arm2Only_Ioc. -/
theorem card_le_sum_sqrt_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) :=
  card_le_sum_sqrt_filter_Ioc h

/-- sum_sqrt_sq_eq_arm2Only_Ioc. -/
theorem sum_sqrt_sq_eq_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt ((f L) ^ 2)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_sq_eq_filter_Ioc

/-- sum_sqrt_add_le_arm2Only_Ioc. -/
theorem sum_sqrt_add_le_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L + g L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.sqrt (f L) + Nat.sqrt (g L)) :=
  sum_sqrt_add_le_filter_Ioc

/-- sum_sqrt_le_card_mul_arm2Only_Ioc. -/
theorem sum_sqrt_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * Nat.sqrt M :=
  sum_sqrt_le_card_mul_filter_Ioc h

/-- sum_sqrt_mul_self_le_arm2Only_Ioc. -/
theorem sum_sqrt_mul_self_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.sqrt (f L) * Nat.sqrt (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_sqrt_mul_self_le_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_sqrt_le_filter_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_le_filter_Ioc

#print axioms B17SlopeTests.sum_add_card_le_sum_sqrt_succ_sq_filter_Ioc

#print axioms B17SlopeTests.sum_sqrt_mono_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_sqrt_filter_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_eq_filter_Ioc

#print axioms B17SlopeTests.sum_sqrt_add_le_filter_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_sqrt_mul_self_le_filter_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_arm1_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_le_arm1_Ioc

#print axioms B17SlopeTests.sum_add_card_le_sum_sqrt_succ_sq_arm1_Ioc

#print axioms B17SlopeTests.sum_sqrt_mono_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_sqrt_arm1_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_eq_arm1_Ioc

#print axioms B17SlopeTests.sum_sqrt_add_le_arm1_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_sqrt_mul_self_le_arm1_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_arm2_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_le_arm2_Ioc

#print axioms B17SlopeTests.sum_add_card_le_sum_sqrt_succ_sq_arm2_Ioc

#print axioms B17SlopeTests.sum_sqrt_mono_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_sqrt_arm2_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_eq_arm2_Ioc

#print axioms B17SlopeTests.sum_sqrt_add_le_arm2_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_sqrt_mul_self_le_arm2_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_either_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_le_either_Ioc

#print axioms B17SlopeTests.sum_add_card_le_sum_sqrt_succ_sq_either_Ioc

#print axioms B17SlopeTests.sum_sqrt_mono_either_Ioc

#print axioms B17SlopeTests.card_le_sum_sqrt_either_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_eq_either_Ioc

#print axioms B17SlopeTests.sum_sqrt_add_le_either_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_sqrt_mul_self_le_either_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_both_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_le_both_Ioc

#print axioms B17SlopeTests.sum_add_card_le_sum_sqrt_succ_sq_both_Ioc

#print axioms B17SlopeTests.sum_sqrt_mono_both_Ioc

#print axioms B17SlopeTests.card_le_sum_sqrt_both_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_eq_both_Ioc

#print axioms B17SlopeTests.sum_sqrt_add_le_both_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_sqrt_mul_self_le_both_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_neither_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_le_neither_Ioc

#print axioms B17SlopeTests.sum_add_card_le_sum_sqrt_succ_sq_neither_Ioc

#print axioms B17SlopeTests.sum_sqrt_mono_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_sqrt_neither_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_eq_neither_Ioc

#print axioms B17SlopeTests.sum_sqrt_add_le_neither_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_sqrt_mul_self_le_neither_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_add_card_le_sum_sqrt_succ_sq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_sqrt_mono_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_sqrt_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_eq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_sqrt_add_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_sqrt_mul_self_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_add_card_le_sum_sqrt_succ_sq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_mono_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_sqrt_arm1Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_eq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_add_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_mul_self_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_add_card_le_sum_sqrt_succ_sq_arm2Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_mono_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_sqrt_arm2Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_sq_eq_arm2Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_add_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_sqrt_mul_self_le_arm2Only_Ioc
