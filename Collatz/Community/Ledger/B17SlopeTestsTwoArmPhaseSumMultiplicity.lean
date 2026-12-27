import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumMinFac

/-!
# B17 slope tests: 2-adic valuation sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius, square-root, base-two logarithm,
bit-length, distinct-prime-factor, prime-factor-list length
and least-prime-factor algebra of arbitrary nonnegative
weights over each arm phase in a horizon window.  Here are
the 2-adic valuation (`multiplicity 2`) identities: domination
by the weight sum, vanishing on odd weights, exact recovery
on powers of two, cardinality below the sum for even nonzero
weights, the cardinality-times-bound estimate, power scaling,
additivity on products, constant powers of two, and
monotonicity under divisibility.  Weights `f` are arbitrary;
this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem multiplicity_two_le_self {n : ℕ} (hn : n ≠ 0) :
    multiplicity 2 n ≤ n := by
  have hdvd : 2 ^ multiplicity 2 n ∣ n :=
    (multiplicity_dvd_iff_le hn).mpr le_rfl
  have hle : 2 ^ multiplicity 2 n ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  exact le_trans (Nat.le_of_lt (Nat.lt_two_pow_self)) hle

private theorem multiplicity_two_eq_zero_of_odd {n : ℕ}
    (h : ¬ 2 ∣ n) : multiplicity 2 n = 0 :=
  multiplicity_eq_zero_of_not_dvd h

private theorem multiplicity_two_pow_eq (c : ℕ) :
    multiplicity 2 (2 ^ c) = c := by
  exact Nat.multiplicity_prime_pow c

private theorem one_le_multiplicity_two_of_even {n : ℕ}
    (hn : n ≠ 0) (h : 2 ∣ n) : 1 ≤ multiplicity 2 n :=
  (multiplicity_dvd_iff_le hn).mp (by simpa using h)

private theorem multiplicity_two_le_of_dvd {a b : ℕ}
    (hb : b ≠ 0) (h : a ∣ b) :
    multiplicity 2 a ≤ multiplicity 2 b := by
  by_cases ha : a = 0
  · subst ha
    exact absurd (Nat.eq_zero_of_zero_dvd h) hb
  · exact (multiplicity_dvd_iff_le hb).mp
      (dvd_trans ((multiplicity_dvd_iff_le ha).mpr le_rfl) h)

/-- Generic: 2-adic valuation sum over a phase is at most
the weight sum for positive weights. -/
theorem sum_multiplicity_two_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L hL =>
    multiplicity_two_le_self (by have := h L hL; omega)

/-- Generic: 2-adic valuation vanishes on odd weights
over a phase. -/
theorem sum_multiplicity_two_odd_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (f L)) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  exact multiplicity_two_eq_zero_of_odd (h L hL)

/-- Generic: powers of two recover the weight sum under
2-adic valuation over a phase. -/
theorem sum_multiplicity_two_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (2 ^ f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_congr rfl fun L _ => multiplicity_two_pow_eq (f L)

/-- Generic: cardinality is at most the 2-adic valuation
sum for even nonzero weights over a phase. -/
theorem card_le_sum_multiplicity_two_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0 ∧ 2 ∣ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (f L) := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    one_le_multiplicity_two_of_even (h L hL).1 (h L hL).2

/-- Generic: 2-adic valuation sum over a phase is at most
cardinality times a bound. -/
theorem sum_multiplicity_two_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      multiplicity 2 (f L) ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          multiplicity 2 (f L))
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum fun L hL => h L hL
    _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: 2-adic valuation scales under powers
over a phase. -/
theorem sum_multiplicity_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 ((f L) ^ c)) =
      c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (f L) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun L _ => Nat.multiplicity_pow _ _

/-- Generic: 2-adic valuation is additive on products
of nonzero weights over a phase. -/
theorem sum_multiplicity_two_mul_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 ((f L) * (g L))) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (f L)) +
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (g L) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun L hL =>
    Nat.multiplicity_mul (h L hL).1 (h L hL).2

/-- Generic: a constant power of two recovers cardinality
times the exponent under 2-adic valuation over a phase. -/
theorem sum_multiplicity_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (2 ^ c)) =
      (Finset.filter p (Finset.Ioc J K)).card * c := by
  rw [multiplicity_two_pow_eq]
  simp [Finset.sum_const, smul_eq_mul]

/-- Generic: 2-adic valuation is monotone under
divisibility over a phase. -/
theorem sum_multiplicity_two_dvd_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      g L ≠ 0 ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        multiplicity 2 (g L) :=
  Finset.sum_le_sum fun L hL =>
    multiplicity_two_le_of_dvd (h L hL).1 (h L hL).2


/-- sum_multiplicity_two_le_arm1_Ioc. -/
theorem sum_multiplicity_two_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_le_filter_Ioc h

/-- sum_multiplicity_two_odd_arm1_Ioc. -/
theorem sum_multiplicity_two_odd_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) = 0 :=
  sum_multiplicity_two_odd_filter_Ioc h

/-- sum_multiplicity_two_two_pow_arm1_Ioc. -/
theorem sum_multiplicity_two_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_two_pow_filter_Ioc

/-- card_le_sum_multiplicity_two_arm1_Ioc. -/
theorem card_le_sum_multiplicity_two_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ 2 ∣ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  card_le_sum_multiplicity_two_filter_Ioc h

/-- sum_multiplicity_two_le_card_mul_arm1_Ioc. -/
theorem sum_multiplicity_two_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_multiplicity_two_le_card_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_arm1_Ioc. -/
theorem sum_multiplicity_two_pow_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) ^ c)) = c * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  sum_multiplicity_two_pow_filter_Ioc

/-- sum_multiplicity_two_mul_arm1_Ioc. -/
theorem sum_multiplicity_two_mul_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) * (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_const_arm1_Ioc. -/
theorem sum_multiplicity_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ c)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_multiplicity_two_pow_const_filter_Ioc

/-- sum_multiplicity_two_dvd_le_arm1_Ioc. -/
theorem sum_multiplicity_two_dvd_le_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ≠ 0 ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_dvd_le_filter_Ioc h

/-- sum_multiplicity_two_le_arm2_Ioc. -/
theorem sum_multiplicity_two_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_le_filter_Ioc h

/-- sum_multiplicity_two_odd_arm2_Ioc. -/
theorem sum_multiplicity_two_odd_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) = 0 :=
  sum_multiplicity_two_odd_filter_Ioc h

/-- sum_multiplicity_two_two_pow_arm2_Ioc. -/
theorem sum_multiplicity_two_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_two_pow_filter_Ioc

/-- card_le_sum_multiplicity_two_arm2_Ioc. -/
theorem card_le_sum_multiplicity_two_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ 2 ∣ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  card_le_sum_multiplicity_two_filter_Ioc h

/-- sum_multiplicity_two_le_card_mul_arm2_Ioc. -/
theorem sum_multiplicity_two_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_multiplicity_two_le_card_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_arm2_Ioc. -/
theorem sum_multiplicity_two_pow_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) ^ c)) = c * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  sum_multiplicity_two_pow_filter_Ioc

/-- sum_multiplicity_two_mul_arm2_Ioc. -/
theorem sum_multiplicity_two_mul_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) * (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_const_arm2_Ioc. -/
theorem sum_multiplicity_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ c)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_multiplicity_two_pow_const_filter_Ioc

/-- sum_multiplicity_two_dvd_le_arm2_Ioc. -/
theorem sum_multiplicity_two_dvd_le_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ≠ 0 ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_dvd_le_filter_Ioc h

/-- sum_multiplicity_two_le_either_Ioc. -/
theorem sum_multiplicity_two_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_le_filter_Ioc h

/-- sum_multiplicity_two_odd_either_Ioc. -/
theorem sum_multiplicity_two_odd_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) = 0 :=
  sum_multiplicity_two_odd_filter_Ioc h

/-- sum_multiplicity_two_two_pow_either_Ioc. -/
theorem sum_multiplicity_two_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_two_pow_filter_Ioc

/-- card_le_sum_multiplicity_two_either_Ioc. -/
theorem card_le_sum_multiplicity_two_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ 2 ∣ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  card_le_sum_multiplicity_two_filter_Ioc h

/-- sum_multiplicity_two_le_card_mul_either_Ioc. -/
theorem sum_multiplicity_two_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_multiplicity_two_le_card_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_either_Ioc. -/
theorem sum_multiplicity_two_pow_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) ^ c)) = c * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  sum_multiplicity_two_pow_filter_Ioc

/-- sum_multiplicity_two_mul_either_Ioc. -/
theorem sum_multiplicity_two_mul_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) * (g L))) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_const_either_Ioc. -/
theorem sum_multiplicity_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ c)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_multiplicity_two_pow_const_filter_Ioc

/-- sum_multiplicity_two_dvd_le_either_Ioc. -/
theorem sum_multiplicity_two_dvd_le_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ≠ 0 ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_dvd_le_filter_Ioc h

/-- sum_multiplicity_two_le_both_Ioc. -/
theorem sum_multiplicity_two_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_le_filter_Ioc h

/-- sum_multiplicity_two_odd_both_Ioc. -/
theorem sum_multiplicity_two_odd_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) = 0 :=
  sum_multiplicity_two_odd_filter_Ioc h

/-- sum_multiplicity_two_two_pow_both_Ioc. -/
theorem sum_multiplicity_two_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_two_pow_filter_Ioc

/-- card_le_sum_multiplicity_two_both_Ioc. -/
theorem card_le_sum_multiplicity_two_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ 2 ∣ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  card_le_sum_multiplicity_two_filter_Ioc h

/-- sum_multiplicity_two_le_card_mul_both_Ioc. -/
theorem sum_multiplicity_two_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_multiplicity_two_le_card_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_both_Ioc. -/
theorem sum_multiplicity_two_pow_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) ^ c)) = c * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  sum_multiplicity_two_pow_filter_Ioc

/-- sum_multiplicity_two_mul_both_Ioc. -/
theorem sum_multiplicity_two_mul_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) * (g L))) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_const_both_Ioc. -/
theorem sum_multiplicity_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ c)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_multiplicity_two_pow_const_filter_Ioc

/-- sum_multiplicity_two_dvd_le_both_Ioc. -/
theorem sum_multiplicity_two_dvd_le_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ≠ 0 ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_dvd_le_filter_Ioc h

/-- sum_multiplicity_two_le_neither_Ioc. -/
theorem sum_multiplicity_two_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_le_filter_Ioc h

/-- sum_multiplicity_two_odd_neither_Ioc. -/
theorem sum_multiplicity_two_odd_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) = 0 :=
  sum_multiplicity_two_odd_filter_Ioc h

/-- sum_multiplicity_two_two_pow_neither_Ioc. -/
theorem sum_multiplicity_two_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_two_pow_filter_Ioc

/-- card_le_sum_multiplicity_two_neither_Ioc. -/
theorem card_le_sum_multiplicity_two_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ 2 ∣ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  card_le_sum_multiplicity_two_filter_Ioc h

/-- sum_multiplicity_two_le_card_mul_neither_Ioc. -/
theorem sum_multiplicity_two_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_multiplicity_two_le_card_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_neither_Ioc. -/
theorem sum_multiplicity_two_pow_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) ^ c)) = c * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  sum_multiplicity_two_pow_filter_Ioc

/-- sum_multiplicity_two_mul_neither_Ioc. -/
theorem sum_multiplicity_two_mul_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) * (g L))) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_const_neither_Ioc. -/
theorem sum_multiplicity_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ c)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_multiplicity_two_pow_const_filter_Ioc

/-- sum_multiplicity_two_dvd_le_neither_Ioc. -/
theorem sum_multiplicity_two_dvd_le_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ≠ 0 ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_dvd_le_filter_Ioc h

/-- sum_multiplicity_two_le_exactlyOne_Ioc. -/
theorem sum_multiplicity_two_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_le_filter_Ioc h

/-- sum_multiplicity_two_odd_exactlyOne_Ioc. -/
theorem sum_multiplicity_two_odd_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) = 0 :=
  sum_multiplicity_two_odd_filter_Ioc h

/-- sum_multiplicity_two_two_pow_exactlyOne_Ioc. -/
theorem sum_multiplicity_two_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_two_pow_filter_Ioc

/-- card_le_sum_multiplicity_two_exactlyOne_Ioc. -/
theorem card_le_sum_multiplicity_two_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ 2 ∣ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  card_le_sum_multiplicity_two_filter_Ioc h

/-- sum_multiplicity_two_le_card_mul_exactlyOne_Ioc. -/
theorem sum_multiplicity_two_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_multiplicity_two_le_card_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_exactlyOne_Ioc. -/
theorem sum_multiplicity_two_pow_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) ^ c)) = c * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  sum_multiplicity_two_pow_filter_Ioc

/-- sum_multiplicity_two_mul_exactlyOne_Ioc. -/
theorem sum_multiplicity_two_mul_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) * (g L))) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_const_exactlyOne_Ioc. -/
theorem sum_multiplicity_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ c)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_multiplicity_two_pow_const_filter_Ioc

/-- sum_multiplicity_two_dvd_le_exactlyOne_Ioc. -/
theorem sum_multiplicity_two_dvd_le_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ≠ 0 ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_dvd_le_filter_Ioc h

/-- sum_multiplicity_two_le_arm1Only_Ioc. -/
theorem sum_multiplicity_two_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_le_filter_Ioc h

/-- sum_multiplicity_two_odd_arm1Only_Ioc. -/
theorem sum_multiplicity_two_odd_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) = 0 :=
  sum_multiplicity_two_odd_filter_Ioc h

/-- sum_multiplicity_two_two_pow_arm1Only_Ioc. -/
theorem sum_multiplicity_two_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_two_pow_filter_Ioc

/-- card_le_sum_multiplicity_two_arm1Only_Ioc. -/
theorem card_le_sum_multiplicity_two_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ 2 ∣ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  card_le_sum_multiplicity_two_filter_Ioc h

/-- sum_multiplicity_two_le_card_mul_arm1Only_Ioc. -/
theorem sum_multiplicity_two_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_multiplicity_two_le_card_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_arm1Only_Ioc. -/
theorem sum_multiplicity_two_pow_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) ^ c)) = c * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  sum_multiplicity_two_pow_filter_Ioc

/-- sum_multiplicity_two_mul_arm1Only_Ioc. -/
theorem sum_multiplicity_two_mul_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) * (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_const_arm1Only_Ioc. -/
theorem sum_multiplicity_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ c)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_multiplicity_two_pow_const_filter_Ioc

/-- sum_multiplicity_two_dvd_le_arm1Only_Ioc. -/
theorem sum_multiplicity_two_dvd_le_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ≠ 0 ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_dvd_le_filter_Ioc h

/-- sum_multiplicity_two_le_arm2Only_Ioc. -/
theorem sum_multiplicity_two_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_le_filter_Ioc h

/-- sum_multiplicity_two_odd_arm2Only_Ioc. -/
theorem sum_multiplicity_two_odd_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) = 0 :=
  sum_multiplicity_two_odd_filter_Ioc h

/-- sum_multiplicity_two_two_pow_arm2Only_Ioc. -/
theorem sum_multiplicity_two_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_multiplicity_two_two_pow_filter_Ioc

/-- card_le_sum_multiplicity_two_arm2Only_Ioc. -/
theorem card_le_sum_multiplicity_two_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ 2 ∣ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  card_le_sum_multiplicity_two_filter_Ioc h

/-- sum_multiplicity_two_le_card_mul_arm2Only_Ioc. -/
theorem sum_multiplicity_two_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_multiplicity_two_le_card_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_arm2Only_Ioc. -/
theorem sum_multiplicity_two_pow_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) ^ c)) = c * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L) :=
  sum_multiplicity_two_pow_filter_Ioc

/-- sum_multiplicity_two_mul_arm2Only_Ioc. -/
theorem sum_multiplicity_two_mul_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 ((f L) * (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_mul_filter_Ioc h

/-- sum_multiplicity_two_pow_const_arm2Only_Ioc. -/
theorem sum_multiplicity_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (2 ^ c)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_multiplicity_two_pow_const_filter_Ioc

/-- sum_multiplicity_two_dvd_le_arm2Only_Ioc. -/
theorem sum_multiplicity_two_dvd_le_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ≠ 0 ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), multiplicity 2 (g L) :=
  sum_multiplicity_two_dvd_le_filter_Ioc h


end B17SlopeTests

#print axioms B17SlopeTests.sum_multiplicity_two_le_filter_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_odd_filter_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_two_pow_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_multiplicity_two_filter_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_mul_filter_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_dvd_le_filter_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_arm1_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_odd_arm1_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_two_pow_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_multiplicity_two_arm1_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_dvd_le_arm1_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_arm2_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_odd_arm2_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_two_pow_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_multiplicity_two_arm2_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_dvd_le_arm2_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_either_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_odd_either_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_two_pow_either_Ioc

#print axioms B17SlopeTests.card_le_sum_multiplicity_two_either_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_mul_either_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_dvd_le_either_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_both_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_odd_both_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_two_pow_both_Ioc

#print axioms B17SlopeTests.card_le_sum_multiplicity_two_both_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_mul_both_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_dvd_le_both_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_neither_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_odd_neither_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_two_pow_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_multiplicity_two_neither_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_mul_neither_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_dvd_le_neither_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_odd_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_multiplicity_two_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_dvd_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_odd_arm1Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_multiplicity_two_arm1Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_dvd_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_odd_arm2Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_multiplicity_two_arm2Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_multiplicity_two_dvd_le_arm2Only_Ioc
