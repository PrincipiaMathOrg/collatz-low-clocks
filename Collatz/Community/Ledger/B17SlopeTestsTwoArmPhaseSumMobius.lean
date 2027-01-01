import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumDivisors

/-!
# B17 slope tests: Möbius sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient and
divisor-sum algebra of arbitrary nonnegative weights over each
arm phase in a horizon window.  Here are the Möbius identities:
absolute-value and signed cardinality bounds, the prime and
unit cases, vanishing on non-squarefree weights, the
squarefree sign formula, prime powers of exponent at least
two, and absolute value one on squarefree weights.  Weights
`f` are arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical
open ArithmeticFunction

/-- Generic: absolute Möbius sum over a phase is at most
the cardinality. -/
theorem sum_abs_moebius_le_card_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        |moebius (f L)|) ≤
      ((Finset.filter p (Finset.Ioc J K)).card : ℤ) := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          |moebius (f L)|)
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
          (1 : ℤ) :=
        Finset.sum_le_sum fun L _ =>
          ArithmeticFunction.abs_moebius_le_one
    _ = ((Finset.filter p (Finset.Ioc J K)).card : ℤ) := by
        simp

/-- Generic: signed Möbius sum over a phase is at least
minus the cardinality. -/
theorem neg_card_le_sum_moebius_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    -((Finset.filter p (Finset.Ioc J K)).card : ℤ) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        moebius (f L) := by
  calc -((Finset.filter p (Finset.Ioc J K)).card : ℤ)
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
          (-1 : ℤ) := by simp
    _ ≤ ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          moebius (f L) :=
        Finset.sum_le_sum fun L _ =>
          neg_le_of_abs_le
            (ArithmeticFunction.abs_moebius_le_one)

/-- Generic: signed Möbius sum over a phase is at most
the cardinality. -/
theorem sum_moebius_le_card_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        moebius (f L)) ≤
      ((Finset.filter p (Finset.Ioc J K)).card : ℤ) := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          moebius (f L))
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
          (1 : ℤ) :=
        Finset.sum_le_sum fun L _ =>
          le_of_abs_le
            (ArithmeticFunction.abs_moebius_le_one)
    _ = ((Finset.filter p (Finset.Ioc J K)).card : ℤ) := by
        simp

/-- Generic: prime weights have Möbius sum minus the
cardinality over a phase. -/
theorem sum_moebius_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        moebius (f L)) =
      -((Finset.filter p (Finset.Ioc J K)).card : ℤ) := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          moebius (f L))
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
          (-1 : ℤ) :=
        Finset.sum_congr rfl fun L hL =>
          ArithmeticFunction.moebius_apply_prime (h L hL)
    _ = -((Finset.filter p (Finset.Ioc J K)).card : ℤ) := by
        simp

/-- Generic: unit weights have Möbius sum the cardinality
over a phase. -/
theorem sum_moebius_one_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        moebius (1 : ℕ)) =
      ((Finset.filter p (Finset.Ioc J K)).card : ℤ) := by
  simp [ArithmeticFunction.moebius_apply_one]

/-- Generic: non-squarefree weights have Möbius sum zero
over a phase. -/
theorem sum_moebius_eq_zero_of_not_squarefree_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      ¬ Squarefree (f L)) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        moebius (f L)) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    (h L hL)

/-- Generic: squarefree weights have Möbius sum given by
the prime-factor sign over a phase. -/
theorem sum_moebius_squarefree_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      Squarefree (f L)) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        moebius (f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (-1 : ℤ) ^ ArithmeticFunction.cardFactors (f L) :=
  Finset.sum_congr rfl fun L hL =>
    ArithmeticFunction.moebius_apply_of_squarefree (h L hL)

/-- Generic: a constant prime power of exponent at least
two has Möbius sum zero over a phase. -/
theorem sum_moebius_prime_pow_filter_Ioc
    {p : ℕ → Prop} {J K c k : ℕ}
    (hc : c.Prime) (hk : 2 ≤ k) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        moebius (c ^ k)) = 0 := by
  have hns : ¬ Squarefree (c ^ k) := by
    intro hs
    have hdvd : c * c ∣ c ^ k := by
      rw [← pow_two]
      exact pow_dvd_pow c hk
    have hunit := hs c hdvd
    rw [Nat.isUnit_iff] at hunit
    exact hc.ne_one hunit
  simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]

/-- Generic: squarefree weights have absolute Möbius sum
the cardinality over a phase. -/
theorem sum_abs_moebius_squarefree_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      Squarefree (f L)) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        |moebius (f L)|) =
      ((Finset.filter p (Finset.Ioc J K)).card : ℤ) := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          |moebius (f L)|)
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
          (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro L hL
        rw [ArithmeticFunction.moebius_apply_of_squarefree
          (h L hL)]
        simp
    _ = ((Finset.filter p (Finset.Ioc J K)).card : ℤ) := by
        simp


/-- sum_abs_moebius_le_card_arm1_Ioc. -/
theorem sum_abs_moebius_le_card_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) ≤ ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_le_card_filter_Ioc

/-- neg_card_le_sum_moebius_arm1_Ioc. -/
theorem neg_card_le_sum_moebius_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    -((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card : ℤ) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), moebius (f L) :=
  neg_card_le_sum_moebius_filter_Ioc

/-- sum_moebius_le_card_arm1_Ioc. -/
theorem sum_moebius_le_card_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), moebius (f L)) ≤ ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_le_card_filter_Ioc

/-- sum_moebius_prime_arm1_Ioc. -/
theorem sum_moebius_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), moebius (f L)) = -((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_prime_filter_Ioc h

/-- sum_moebius_one_arm1_Ioc. -/
theorem sum_moebius_one_arm1_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), moebius (1 : ℕ)) = ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_one_filter_Ioc

/-- sum_moebius_eq_zero_of_not_squarefree_arm1_Ioc. -/
theorem sum_moebius_eq_zero_of_not_squarefree_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ¬ Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), moebius (f L)) = 0 :=
  sum_moebius_eq_zero_of_not_squarefree_filter_Ioc h

/-- sum_moebius_squarefree_arm1_Ioc. -/
theorem sum_moebius_squarefree_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), moebius (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (-1 : ℤ) ^ ArithmeticFunction.cardFactors (f L) :=
  sum_moebius_squarefree_filter_Ioc h

/-- sum_moebius_prime_pow_arm1_Ioc. -/
theorem sum_moebius_prime_pow_arm1_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 2 ≤ k) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), moebius (c ^ k)) = 0 :=
  sum_moebius_prime_pow_filter_Ioc hc hk

/-- sum_abs_moebius_squarefree_arm1_Ioc. -/
theorem sum_abs_moebius_squarefree_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) = ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_squarefree_filter_Ioc h

/-- sum_abs_moebius_le_card_arm2_Ioc. -/
theorem sum_abs_moebius_le_card_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) ≤ ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_le_card_filter_Ioc

/-- neg_card_le_sum_moebius_arm2_Ioc. -/
theorem neg_card_le_sum_moebius_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    -((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card : ℤ) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), moebius (f L) :=
  neg_card_le_sum_moebius_filter_Ioc

/-- sum_moebius_le_card_arm2_Ioc. -/
theorem sum_moebius_le_card_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), moebius (f L)) ≤ ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_le_card_filter_Ioc

/-- sum_moebius_prime_arm2_Ioc. -/
theorem sum_moebius_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), moebius (f L)) = -((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_prime_filter_Ioc h

/-- sum_moebius_one_arm2_Ioc. -/
theorem sum_moebius_one_arm2_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), moebius (1 : ℕ)) = ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_one_filter_Ioc

/-- sum_moebius_eq_zero_of_not_squarefree_arm2_Ioc. -/
theorem sum_moebius_eq_zero_of_not_squarefree_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ¬ Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), moebius (f L)) = 0 :=
  sum_moebius_eq_zero_of_not_squarefree_filter_Ioc h

/-- sum_moebius_squarefree_arm2_Ioc. -/
theorem sum_moebius_squarefree_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), moebius (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (-1 : ℤ) ^ ArithmeticFunction.cardFactors (f L) :=
  sum_moebius_squarefree_filter_Ioc h

/-- sum_moebius_prime_pow_arm2_Ioc. -/
theorem sum_moebius_prime_pow_arm2_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 2 ≤ k) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), moebius (c ^ k)) = 0 :=
  sum_moebius_prime_pow_filter_Ioc hc hk

/-- sum_abs_moebius_squarefree_arm2_Ioc. -/
theorem sum_abs_moebius_squarefree_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) = ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_squarefree_filter_Ioc h

/-- sum_abs_moebius_le_card_either_Ioc. -/
theorem sum_abs_moebius_le_card_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) ≤ ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_le_card_filter_Ioc

/-- neg_card_le_sum_moebius_either_Ioc. -/
theorem neg_card_le_sum_moebius_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    -((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), moebius (f L) :=
  neg_card_le_sum_moebius_filter_Ioc

/-- sum_moebius_le_card_either_Ioc. -/
theorem sum_moebius_le_card_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), moebius (f L)) ≤ ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_le_card_filter_Ioc

/-- sum_moebius_prime_either_Ioc. -/
theorem sum_moebius_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = -((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_prime_filter_Ioc h

/-- sum_moebius_one_either_Ioc. -/
theorem sum_moebius_one_either_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), moebius (1 : ℕ)) = ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_one_filter_Ioc

/-- sum_moebius_eq_zero_of_not_squarefree_either_Ioc. -/
theorem sum_moebius_eq_zero_of_not_squarefree_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ¬ Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = 0 :=
  sum_moebius_eq_zero_of_not_squarefree_filter_Ioc h

/-- sum_moebius_squarefree_either_Ioc. -/
theorem sum_moebius_squarefree_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (-1 : ℤ) ^ ArithmeticFunction.cardFactors (f L) :=
  sum_moebius_squarefree_filter_Ioc h

/-- sum_moebius_prime_pow_either_Ioc. -/
theorem sum_moebius_prime_pow_either_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 2 ≤ k) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), moebius (c ^ k)) = 0 :=
  sum_moebius_prime_pow_filter_Ioc hc hk

/-- sum_abs_moebius_squarefree_either_Ioc. -/
theorem sum_abs_moebius_squarefree_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) = ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_squarefree_filter_Ioc h

/-- sum_abs_moebius_le_card_both_Ioc. -/
theorem sum_abs_moebius_le_card_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) ≤ ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_le_card_filter_Ioc

/-- neg_card_le_sum_moebius_both_Ioc. -/
theorem neg_card_le_sum_moebius_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    -((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card : ℤ) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), moebius (f L) :=
  neg_card_le_sum_moebius_filter_Ioc

/-- sum_moebius_le_card_both_Ioc. -/
theorem sum_moebius_le_card_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), moebius (f L)) ≤ ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_le_card_filter_Ioc

/-- sum_moebius_prime_both_Ioc. -/
theorem sum_moebius_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = -((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_prime_filter_Ioc h

/-- sum_moebius_one_both_Ioc. -/
theorem sum_moebius_one_both_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), moebius (1 : ℕ)) = ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_one_filter_Ioc

/-- sum_moebius_eq_zero_of_not_squarefree_both_Ioc. -/
theorem sum_moebius_eq_zero_of_not_squarefree_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ¬ Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = 0 :=
  sum_moebius_eq_zero_of_not_squarefree_filter_Ioc h

/-- sum_moebius_squarefree_both_Ioc. -/
theorem sum_moebius_squarefree_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (-1 : ℤ) ^ ArithmeticFunction.cardFactors (f L) :=
  sum_moebius_squarefree_filter_Ioc h

/-- sum_moebius_prime_pow_both_Ioc. -/
theorem sum_moebius_prime_pow_both_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 2 ≤ k) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), moebius (c ^ k)) = 0 :=
  sum_moebius_prime_pow_filter_Ioc hc hk

/-- sum_abs_moebius_squarefree_both_Ioc. -/
theorem sum_abs_moebius_squarefree_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) = ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_squarefree_filter_Ioc h

/-- sum_abs_moebius_le_card_neither_Ioc. -/
theorem sum_abs_moebius_le_card_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) ≤ ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_le_card_filter_Ioc

/-- neg_card_le_sum_moebius_neither_Ioc. -/
theorem neg_card_le_sum_moebius_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    -((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), moebius (f L) :=
  neg_card_le_sum_moebius_filter_Ioc

/-- sum_moebius_le_card_neither_Ioc. -/
theorem sum_moebius_le_card_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), moebius (f L)) ≤ ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_le_card_filter_Ioc

/-- sum_moebius_prime_neither_Ioc. -/
theorem sum_moebius_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = -((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_prime_filter_Ioc h

/-- sum_moebius_one_neither_Ioc. -/
theorem sum_moebius_one_neither_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), moebius (1 : ℕ)) = ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_one_filter_Ioc

/-- sum_moebius_eq_zero_of_not_squarefree_neither_Ioc. -/
theorem sum_moebius_eq_zero_of_not_squarefree_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ¬ Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = 0 :=
  sum_moebius_eq_zero_of_not_squarefree_filter_Ioc h

/-- sum_moebius_squarefree_neither_Ioc. -/
theorem sum_moebius_squarefree_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (-1 : ℤ) ^ ArithmeticFunction.cardFactors (f L) :=
  sum_moebius_squarefree_filter_Ioc h

/-- sum_moebius_prime_pow_neither_Ioc. -/
theorem sum_moebius_prime_pow_neither_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 2 ≤ k) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), moebius (c ^ k)) = 0 :=
  sum_moebius_prime_pow_filter_Ioc hc hk

/-- sum_abs_moebius_squarefree_neither_Ioc. -/
theorem sum_abs_moebius_squarefree_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) = ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_squarefree_filter_Ioc h

/-- sum_abs_moebius_le_card_exactlyOne_Ioc. -/
theorem sum_abs_moebius_le_card_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) ≤ ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_le_card_filter_Ioc

/-- neg_card_le_sum_moebius_exactlyOne_Ioc. -/
theorem neg_card_le_sum_moebius_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    -((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card : ℤ) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), moebius (f L) :=
  neg_card_le_sum_moebius_filter_Ioc

/-- sum_moebius_le_card_exactlyOne_Ioc. -/
theorem sum_moebius_le_card_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), moebius (f L)) ≤ ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_le_card_filter_Ioc

/-- sum_moebius_prime_exactlyOne_Ioc. -/
theorem sum_moebius_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = -((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_prime_filter_Ioc h

/-- sum_moebius_one_exactlyOne_Ioc. -/
theorem sum_moebius_one_exactlyOne_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), moebius (1 : ℕ)) = ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_one_filter_Ioc

/-- sum_moebius_eq_zero_of_not_squarefree_exactlyOne_Ioc. -/
theorem sum_moebius_eq_zero_of_not_squarefree_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ¬ Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = 0 :=
  sum_moebius_eq_zero_of_not_squarefree_filter_Ioc h

/-- sum_moebius_squarefree_exactlyOne_Ioc. -/
theorem sum_moebius_squarefree_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (-1 : ℤ) ^ ArithmeticFunction.cardFactors (f L) :=
  sum_moebius_squarefree_filter_Ioc h

/-- sum_moebius_prime_pow_exactlyOne_Ioc. -/
theorem sum_moebius_prime_pow_exactlyOne_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 2 ≤ k) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), moebius (c ^ k)) = 0 :=
  sum_moebius_prime_pow_filter_Ioc hc hk

/-- sum_abs_moebius_squarefree_exactlyOne_Ioc. -/
theorem sum_abs_moebius_squarefree_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) = ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_squarefree_filter_Ioc h

/-- sum_abs_moebius_le_card_arm1Only_Ioc. -/
theorem sum_abs_moebius_le_card_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) ≤ ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_le_card_filter_Ioc

/-- neg_card_le_sum_moebius_arm1Only_Ioc. -/
theorem neg_card_le_sum_moebius_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    -((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), moebius (f L) :=
  neg_card_le_sum_moebius_filter_Ioc

/-- sum_moebius_le_card_arm1Only_Ioc. -/
theorem sum_moebius_le_card_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), moebius (f L)) ≤ ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_le_card_filter_Ioc

/-- sum_moebius_prime_arm1Only_Ioc. -/
theorem sum_moebius_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = -((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_prime_filter_Ioc h

/-- sum_moebius_one_arm1Only_Ioc. -/
theorem sum_moebius_one_arm1Only_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), moebius (1 : ℕ)) = ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_one_filter_Ioc

/-- sum_moebius_eq_zero_of_not_squarefree_arm1Only_Ioc. -/
theorem sum_moebius_eq_zero_of_not_squarefree_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ¬ Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = 0 :=
  sum_moebius_eq_zero_of_not_squarefree_filter_Ioc h

/-- sum_moebius_squarefree_arm1Only_Ioc. -/
theorem sum_moebius_squarefree_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (-1 : ℤ) ^ ArithmeticFunction.cardFactors (f L) :=
  sum_moebius_squarefree_filter_Ioc h

/-- sum_moebius_prime_pow_arm1Only_Ioc. -/
theorem sum_moebius_prime_pow_arm1Only_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 2 ≤ k) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), moebius (c ^ k)) = 0 :=
  sum_moebius_prime_pow_filter_Ioc hc hk

/-- sum_abs_moebius_squarefree_arm1Only_Ioc. -/
theorem sum_abs_moebius_squarefree_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) = ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_squarefree_filter_Ioc h

/-- sum_abs_moebius_le_card_arm2Only_Ioc. -/
theorem sum_abs_moebius_le_card_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) ≤ ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_le_card_filter_Ioc

/-- neg_card_le_sum_moebius_arm2Only_Ioc. -/
theorem neg_card_le_sum_moebius_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    -((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), moebius (f L) :=
  neg_card_le_sum_moebius_filter_Ioc

/-- sum_moebius_le_card_arm2Only_Ioc. -/
theorem sum_moebius_le_card_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), moebius (f L)) ≤ ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_le_card_filter_Ioc

/-- sum_moebius_prime_arm2Only_Ioc. -/
theorem sum_moebius_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = -((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_prime_filter_Ioc h

/-- sum_moebius_one_arm2Only_Ioc. -/
theorem sum_moebius_one_arm2Only_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), moebius (1 : ℕ)) = ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_moebius_one_filter_Ioc

/-- sum_moebius_eq_zero_of_not_squarefree_arm2Only_Ioc. -/
theorem sum_moebius_eq_zero_of_not_squarefree_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ¬ Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = 0 :=
  sum_moebius_eq_zero_of_not_squarefree_filter_Ioc h

/-- sum_moebius_squarefree_arm2Only_Ioc. -/
theorem sum_moebius_squarefree_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), moebius (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (-1 : ℤ) ^ ArithmeticFunction.cardFactors (f L) :=
  sum_moebius_squarefree_filter_Ioc h

/-- sum_moebius_prime_pow_arm2Only_Ioc. -/
theorem sum_moebius_prime_pow_arm2Only_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 2 ≤ k) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), moebius (c ^ k)) = 0 :=
  sum_moebius_prime_pow_filter_Ioc hc hk

/-- sum_abs_moebius_squarefree_arm2Only_Ioc. -/
theorem sum_abs_moebius_squarefree_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Squarefree (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), |moebius (f L)|) = ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card : ℤ) :=
  sum_abs_moebius_squarefree_filter_Ioc h


end B17SlopeTests

#print axioms B17SlopeTests.sum_abs_moebius_le_card_filter_Ioc

#print axioms B17SlopeTests.neg_card_le_sum_moebius_filter_Ioc

#print axioms B17SlopeTests.sum_moebius_le_card_filter_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_filter_Ioc

#print axioms B17SlopeTests.sum_moebius_one_filter_Ioc

#print axioms B17SlopeTests.sum_moebius_eq_zero_of_not_squarefree_filter_Ioc

#print axioms B17SlopeTests.sum_moebius_squarefree_filter_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_pow_filter_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_squarefree_filter_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_le_card_arm1_Ioc

#print axioms B17SlopeTests.neg_card_le_sum_moebius_arm1_Ioc

#print axioms B17SlopeTests.sum_moebius_le_card_arm1_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_arm1_Ioc

#print axioms B17SlopeTests.sum_moebius_one_arm1_Ioc

#print axioms B17SlopeTests.sum_moebius_eq_zero_of_not_squarefree_arm1_Ioc

#print axioms B17SlopeTests.sum_moebius_squarefree_arm1_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_squarefree_arm1_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_le_card_arm2_Ioc

#print axioms B17SlopeTests.neg_card_le_sum_moebius_arm2_Ioc

#print axioms B17SlopeTests.sum_moebius_le_card_arm2_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_arm2_Ioc

#print axioms B17SlopeTests.sum_moebius_one_arm2_Ioc

#print axioms B17SlopeTests.sum_moebius_eq_zero_of_not_squarefree_arm2_Ioc

#print axioms B17SlopeTests.sum_moebius_squarefree_arm2_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_squarefree_arm2_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_le_card_either_Ioc

#print axioms B17SlopeTests.neg_card_le_sum_moebius_either_Ioc

#print axioms B17SlopeTests.sum_moebius_le_card_either_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_either_Ioc

#print axioms B17SlopeTests.sum_moebius_one_either_Ioc

#print axioms B17SlopeTests.sum_moebius_eq_zero_of_not_squarefree_either_Ioc

#print axioms B17SlopeTests.sum_moebius_squarefree_either_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_pow_either_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_squarefree_either_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_le_card_both_Ioc

#print axioms B17SlopeTests.neg_card_le_sum_moebius_both_Ioc

#print axioms B17SlopeTests.sum_moebius_le_card_both_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_both_Ioc

#print axioms B17SlopeTests.sum_moebius_one_both_Ioc

#print axioms B17SlopeTests.sum_moebius_eq_zero_of_not_squarefree_both_Ioc

#print axioms B17SlopeTests.sum_moebius_squarefree_both_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_pow_both_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_squarefree_both_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_le_card_neither_Ioc

#print axioms B17SlopeTests.neg_card_le_sum_moebius_neither_Ioc

#print axioms B17SlopeTests.sum_moebius_le_card_neither_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_neither_Ioc

#print axioms B17SlopeTests.sum_moebius_one_neither_Ioc

#print axioms B17SlopeTests.sum_moebius_eq_zero_of_not_squarefree_neither_Ioc

#print axioms B17SlopeTests.sum_moebius_squarefree_neither_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_pow_neither_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_squarefree_neither_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_le_card_exactlyOne_Ioc

#print axioms B17SlopeTests.neg_card_le_sum_moebius_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_moebius_le_card_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_moebius_one_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_moebius_eq_zero_of_not_squarefree_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_moebius_squarefree_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_squarefree_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_le_card_arm1Only_Ioc

#print axioms B17SlopeTests.neg_card_le_sum_moebius_arm1Only_Ioc

#print axioms B17SlopeTests.sum_moebius_le_card_arm1Only_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_arm1Only_Ioc

#print axioms B17SlopeTests.sum_moebius_one_arm1Only_Ioc

#print axioms B17SlopeTests.sum_moebius_eq_zero_of_not_squarefree_arm1Only_Ioc

#print axioms B17SlopeTests.sum_moebius_squarefree_arm1Only_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_squarefree_arm1Only_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_le_card_arm2Only_Ioc

#print axioms B17SlopeTests.neg_card_le_sum_moebius_arm2Only_Ioc

#print axioms B17SlopeTests.sum_moebius_le_card_arm2Only_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_arm2Only_Ioc

#print axioms B17SlopeTests.sum_moebius_one_arm2Only_Ioc

#print axioms B17SlopeTests.sum_moebius_eq_zero_of_not_squarefree_arm2Only_Ioc

#print axioms B17SlopeTests.sum_moebius_squarefree_arm2Only_Ioc

#print axioms B17SlopeTests.sum_moebius_prime_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_abs_moebius_squarefree_arm2Only_Ioc
