import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumMultiplicity

/-!
# B17 slope tests: odd-part sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius, square-root, base-two logarithm,
bit-length, distinct-prime-factor, prime-factor-list length,
least-prime-factor and 2-adic multiplicity algebra of
arbitrary nonnegative weights over each arm phase in a
horizon window.  Here are the odd-part (`ordCompl[2]`)
identities: domination by the weight sum, exact recovery on
odd weights, invariance under doubling, cardinality below
the sum for nonzero weights, the cardinality-times-bound
estimate, power scaling, multiplicativity on products,
constant powers of two, and invariance under multiplication
by a power of two.  Weights `f` are arbitrary; this is not
another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem ordCompl_two_pow_eq_one (c : ℕ) :
    ordCompl[2] (2 ^ c) = 1 := by
  show (2 ^ c) / 2 ^ ((2 ^ c).factorization 2) = 1
  rw [Nat.Prime.factorization_pow Nat.prime_two]
  simp

private theorem ordCompl_two_eq_self_of_odd {n : ℕ}
    (h : ¬ 2 ∣ n) : ordCompl[2] n = n := by
  show n / 2 ^ (n.factorization 2) = n
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  simp

private theorem ordCompl_two_pow (n c : ℕ) :
    ordCompl[2] (n ^ c) = (ordCompl[2] n) ^ c := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ, Nat.ordCompl_mul, ih, pow_succ]

private theorem ordCompl_two_mul (n : ℕ) :
    ordCompl[2] (2 * n) = ordCompl[2] n := by
  rw [Nat.ordCompl_mul]
  norm_num [ordCompl_two_pow_eq_one 1]

private theorem ordCompl_two_pow_mul (c n : ℕ) :
    ordCompl[2] (2 ^ c * n) = ordCompl[2] n := by
  rw [Nat.ordCompl_mul, ordCompl_two_pow_eq_one, one_mul]

/-- Generic: odd-part sum over a phase is at most
the weight sum. -/
theorem sum_ordCompl_two_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L _ => Nat.ordCompl_le (f L) 2

/-- Generic: odd part recovers odd weights over a phase. -/
theorem sum_ordCompl_two_odd_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] (f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_congr rfl fun L hL =>
    ordCompl_two_eq_self_of_odd (h L hL)

/-- Generic: odd part is invariant under doubling
over a phase. -/
theorem sum_ordCompl_two_two_mul_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] (2 * f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] (f L) :=
  Finset.sum_congr rfl fun L _ => ordCompl_two_mul (f L)

/-- Generic: cardinality is at most the odd-part
sum for nonzero weights over a phase. -/
theorem card_le_sum_ordCompl_two_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] (f L) := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    Nat.ordCompl_pos 2 (h L hL)

/-- Generic: odd-part sum over a phase is at most
cardinality times a bound. -/
theorem sum_ordCompl_two_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      ordCompl[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          ordCompl[2] (f L))
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum fun L hL => h L hL
    _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: odd part scales under powers
over a phase. -/
theorem sum_ordCompl_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] ((f L) ^ c)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (ordCompl[2] (f L)) ^ c :=
  Finset.sum_congr rfl fun L _ => ordCompl_two_pow (f L) c

/-- Generic: odd part is multiplicative on products
over a phase. -/
theorem sum_ordCompl_two_mul_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] ((f L) * (g L))) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] (f L) * ordCompl[2] (g L) :=
  Finset.sum_congr rfl fun L _ => Nat.ordCompl_mul _ _ _

/-- Generic: a constant power of two recovers
cardinality under odd part over a phase. -/
theorem sum_ordCompl_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] (2 ^ c)) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  rw [ordCompl_two_pow_eq_one]
  simp

/-- Generic: odd part is invariant under multiplication
by a power of two over a phase. -/
theorem sum_ordCompl_two_pow_mul_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] (2 ^ c * f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordCompl[2] (f L) :=
  Finset.sum_congr rfl fun L _ => ordCompl_two_pow_mul c (f L)


/-- sum_ordCompl_two_le_arm1_Ioc. -/
theorem sum_ordCompl_two_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_le_filter_Ioc

/-- sum_ordCompl_two_odd_arm1_Ioc. -/
theorem sum_ordCompl_two_odd_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_odd_filter_Ioc h

/-- sum_ordCompl_two_two_mul_arm1_Ioc. -/
theorem sum_ordCompl_two_two_mul_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_two_mul_filter_Ioc

/-- card_le_sum_ordCompl_two_arm1_Ioc. -/
theorem card_le_sum_ordCompl_two_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  card_le_sum_ordCompl_two_filter_Ioc h

/-- sum_ordCompl_two_le_card_mul_arm1_Ioc. -/
theorem sum_ordCompl_two_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordCompl_two_le_card_mul_filter_Ioc h

/-- sum_ordCompl_two_pow_arm1_Ioc. -/
theorem sum_ordCompl_two_pow_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (ordCompl[2] (f L)) ^ c :=
  sum_ordCompl_two_pow_filter_Ioc

/-- sum_ordCompl_two_mul_arm1_Ioc. -/
theorem sum_ordCompl_two_mul_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) * ordCompl[2] (g L) :=
  sum_ordCompl_two_mul_filter_Ioc

/-- sum_ordCompl_two_pow_const_arm1_Ioc. -/
theorem sum_ordCompl_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordCompl_two_pow_const_filter_Ioc

/-- sum_ordCompl_two_pow_mul_arm1_Ioc. -/
theorem sum_ordCompl_two_pow_mul_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_pow_mul_filter_Ioc

/-- sum_ordCompl_two_le_arm2_Ioc. -/
theorem sum_ordCompl_two_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_le_filter_Ioc

/-- sum_ordCompl_two_odd_arm2_Ioc. -/
theorem sum_ordCompl_two_odd_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_odd_filter_Ioc h

/-- sum_ordCompl_two_two_mul_arm2_Ioc. -/
theorem sum_ordCompl_two_two_mul_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_two_mul_filter_Ioc

/-- card_le_sum_ordCompl_two_arm2_Ioc. -/
theorem card_le_sum_ordCompl_two_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  card_le_sum_ordCompl_two_filter_Ioc h

/-- sum_ordCompl_two_le_card_mul_arm2_Ioc. -/
theorem sum_ordCompl_two_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordCompl_two_le_card_mul_filter_Ioc h

/-- sum_ordCompl_two_pow_arm2_Ioc. -/
theorem sum_ordCompl_two_pow_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (ordCompl[2] (f L)) ^ c :=
  sum_ordCompl_two_pow_filter_Ioc

/-- sum_ordCompl_two_mul_arm2_Ioc. -/
theorem sum_ordCompl_two_mul_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) * ordCompl[2] (g L) :=
  sum_ordCompl_two_mul_filter_Ioc

/-- sum_ordCompl_two_pow_const_arm2_Ioc. -/
theorem sum_ordCompl_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordCompl_two_pow_const_filter_Ioc

/-- sum_ordCompl_two_pow_mul_arm2_Ioc. -/
theorem sum_ordCompl_two_pow_mul_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_pow_mul_filter_Ioc

/-- sum_ordCompl_two_le_either_Ioc. -/
theorem sum_ordCompl_two_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_le_filter_Ioc

/-- sum_ordCompl_two_odd_either_Ioc. -/
theorem sum_ordCompl_two_odd_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_odd_filter_Ioc h

/-- sum_ordCompl_two_two_mul_either_Ioc. -/
theorem sum_ordCompl_two_two_mul_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_two_mul_filter_Ioc

/-- card_le_sum_ordCompl_two_either_Ioc. -/
theorem card_le_sum_ordCompl_two_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  card_le_sum_ordCompl_two_filter_Ioc h

/-- sum_ordCompl_two_le_card_mul_either_Ioc. -/
theorem sum_ordCompl_two_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordCompl_two_le_card_mul_filter_Ioc h

/-- sum_ordCompl_two_pow_either_Ioc. -/
theorem sum_ordCompl_two_pow_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (ordCompl[2] (f L)) ^ c :=
  sum_ordCompl_two_pow_filter_Ioc

/-- sum_ordCompl_two_mul_either_Ioc. -/
theorem sum_ordCompl_two_mul_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) * ordCompl[2] (g L) :=
  sum_ordCompl_two_mul_filter_Ioc

/-- sum_ordCompl_two_pow_const_either_Ioc. -/
theorem sum_ordCompl_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordCompl_two_pow_const_filter_Ioc

/-- sum_ordCompl_two_pow_mul_either_Ioc. -/
theorem sum_ordCompl_two_pow_mul_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c * f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_pow_mul_filter_Ioc

/-- sum_ordCompl_two_le_both_Ioc. -/
theorem sum_ordCompl_two_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_le_filter_Ioc

/-- sum_ordCompl_two_odd_both_Ioc. -/
theorem sum_ordCompl_two_odd_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_odd_filter_Ioc h

/-- sum_ordCompl_two_two_mul_both_Ioc. -/
theorem sum_ordCompl_two_two_mul_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_two_mul_filter_Ioc

/-- card_le_sum_ordCompl_two_both_Ioc. -/
theorem card_le_sum_ordCompl_two_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  card_le_sum_ordCompl_two_filter_Ioc h

/-- sum_ordCompl_two_le_card_mul_both_Ioc. -/
theorem sum_ordCompl_two_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordCompl_two_le_card_mul_filter_Ioc h

/-- sum_ordCompl_two_pow_both_Ioc. -/
theorem sum_ordCompl_two_pow_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (ordCompl[2] (f L)) ^ c :=
  sum_ordCompl_two_pow_filter_Ioc

/-- sum_ordCompl_two_mul_both_Ioc. -/
theorem sum_ordCompl_two_mul_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) * ordCompl[2] (g L) :=
  sum_ordCompl_two_mul_filter_Ioc

/-- sum_ordCompl_two_pow_const_both_Ioc. -/
theorem sum_ordCompl_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordCompl_two_pow_const_filter_Ioc

/-- sum_ordCompl_two_pow_mul_both_Ioc. -/
theorem sum_ordCompl_two_pow_mul_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c * f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_pow_mul_filter_Ioc

/-- sum_ordCompl_two_le_neither_Ioc. -/
theorem sum_ordCompl_two_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_le_filter_Ioc

/-- sum_ordCompl_two_odd_neither_Ioc. -/
theorem sum_ordCompl_two_odd_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_odd_filter_Ioc h

/-- sum_ordCompl_two_two_mul_neither_Ioc. -/
theorem sum_ordCompl_two_two_mul_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_two_mul_filter_Ioc

/-- card_le_sum_ordCompl_two_neither_Ioc. -/
theorem card_le_sum_ordCompl_two_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  card_le_sum_ordCompl_two_filter_Ioc h

/-- sum_ordCompl_two_le_card_mul_neither_Ioc. -/
theorem sum_ordCompl_two_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordCompl_two_le_card_mul_filter_Ioc h

/-- sum_ordCompl_two_pow_neither_Ioc. -/
theorem sum_ordCompl_two_pow_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (ordCompl[2] (f L)) ^ c :=
  sum_ordCompl_two_pow_filter_Ioc

/-- sum_ordCompl_two_mul_neither_Ioc. -/
theorem sum_ordCompl_two_mul_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) * ordCompl[2] (g L) :=
  sum_ordCompl_two_mul_filter_Ioc

/-- sum_ordCompl_two_pow_const_neither_Ioc. -/
theorem sum_ordCompl_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordCompl_two_pow_const_filter_Ioc

/-- sum_ordCompl_two_pow_mul_neither_Ioc. -/
theorem sum_ordCompl_two_pow_mul_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c * f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_pow_mul_filter_Ioc

/-- sum_ordCompl_two_le_exactlyOne_Ioc. -/
theorem sum_ordCompl_two_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_le_filter_Ioc

/-- sum_ordCompl_two_odd_exactlyOne_Ioc. -/
theorem sum_ordCompl_two_odd_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_odd_filter_Ioc h

/-- sum_ordCompl_two_two_mul_exactlyOne_Ioc. -/
theorem sum_ordCompl_two_two_mul_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_two_mul_filter_Ioc

/-- card_le_sum_ordCompl_two_exactlyOne_Ioc. -/
theorem card_le_sum_ordCompl_two_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  card_le_sum_ordCompl_two_filter_Ioc h

/-- sum_ordCompl_two_le_card_mul_exactlyOne_Ioc. -/
theorem sum_ordCompl_two_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordCompl_two_le_card_mul_filter_Ioc h

/-- sum_ordCompl_two_pow_exactlyOne_Ioc. -/
theorem sum_ordCompl_two_pow_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (ordCompl[2] (f L)) ^ c :=
  sum_ordCompl_two_pow_filter_Ioc

/-- sum_ordCompl_two_mul_exactlyOne_Ioc. -/
theorem sum_ordCompl_two_mul_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) * ordCompl[2] (g L) :=
  sum_ordCompl_two_mul_filter_Ioc

/-- sum_ordCompl_two_pow_const_exactlyOne_Ioc. -/
theorem sum_ordCompl_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordCompl_two_pow_const_filter_Ioc

/-- sum_ordCompl_two_pow_mul_exactlyOne_Ioc. -/
theorem sum_ordCompl_two_pow_mul_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c * f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_pow_mul_filter_Ioc

/-- sum_ordCompl_two_le_arm1Only_Ioc. -/
theorem sum_ordCompl_two_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_le_filter_Ioc

/-- sum_ordCompl_two_odd_arm1Only_Ioc. -/
theorem sum_ordCompl_two_odd_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_odd_filter_Ioc h

/-- sum_ordCompl_two_two_mul_arm1Only_Ioc. -/
theorem sum_ordCompl_two_two_mul_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_two_mul_filter_Ioc

/-- card_le_sum_ordCompl_two_arm1Only_Ioc. -/
theorem card_le_sum_ordCompl_two_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  card_le_sum_ordCompl_two_filter_Ioc h

/-- sum_ordCompl_two_le_card_mul_arm1Only_Ioc. -/
theorem sum_ordCompl_two_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordCompl_two_le_card_mul_filter_Ioc h

/-- sum_ordCompl_two_pow_arm1Only_Ioc. -/
theorem sum_ordCompl_two_pow_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (ordCompl[2] (f L)) ^ c :=
  sum_ordCompl_two_pow_filter_Ioc

/-- sum_ordCompl_two_mul_arm1Only_Ioc. -/
theorem sum_ordCompl_two_mul_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) * ordCompl[2] (g L) :=
  sum_ordCompl_two_mul_filter_Ioc

/-- sum_ordCompl_two_pow_const_arm1Only_Ioc. -/
theorem sum_ordCompl_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordCompl_two_pow_const_filter_Ioc

/-- sum_ordCompl_two_pow_mul_arm1Only_Ioc. -/
theorem sum_ordCompl_two_pow_mul_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_pow_mul_filter_Ioc

/-- sum_ordCompl_two_le_arm2Only_Ioc. -/
theorem sum_ordCompl_two_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_le_filter_Ioc

/-- sum_ordCompl_two_odd_arm2Only_Ioc. -/
theorem sum_ordCompl_two_odd_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordCompl_two_odd_filter_Ioc h

/-- sum_ordCompl_two_two_mul_arm2Only_Ioc. -/
theorem sum_ordCompl_two_two_mul_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_two_mul_filter_Ioc

/-- card_le_sum_ordCompl_two_arm2Only_Ioc. -/
theorem card_le_sum_ordCompl_two_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  card_le_sum_ordCompl_two_filter_Ioc h

/-- sum_ordCompl_two_le_card_mul_arm2Only_Ioc. -/
theorem sum_ordCompl_two_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordCompl_two_le_card_mul_filter_Ioc h

/-- sum_ordCompl_two_pow_arm2Only_Ioc. -/
theorem sum_ordCompl_two_pow_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (ordCompl[2] (f L)) ^ c :=
  sum_ordCompl_two_pow_filter_Ioc

/-- sum_ordCompl_two_mul_arm2Only_Ioc. -/
theorem sum_ordCompl_two_mul_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) * ordCompl[2] (g L) :=
  sum_ordCompl_two_mul_filter_Ioc

/-- sum_ordCompl_two_pow_const_arm2Only_Ioc. -/
theorem sum_ordCompl_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordCompl_two_pow_const_filter_Ioc

/-- sum_ordCompl_two_pow_mul_arm2Only_Ioc. -/
theorem sum_ordCompl_two_pow_mul_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (2 ^ c * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordCompl[2] (f L) :=
  sum_ordCompl_two_pow_mul_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_ordCompl_two_le_filter_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_odd_filter_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_two_mul_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_ordCompl_two_filter_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_mul_filter_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_mul_filter_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_arm1_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_odd_arm1_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_two_mul_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_ordCompl_two_arm1_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_arm2_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_odd_arm2_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_two_mul_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_ordCompl_two_arm2_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_either_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_odd_either_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_two_mul_either_Ioc

#print axioms B17SlopeTests.card_le_sum_ordCompl_two_either_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_mul_either_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_mul_either_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_both_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_odd_both_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_two_mul_both_Ioc

#print axioms B17SlopeTests.card_le_sum_ordCompl_two_both_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_mul_both_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_mul_both_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_neither_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_odd_neither_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_two_mul_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_ordCompl_two_neither_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_mul_neither_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_mul_neither_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_odd_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_two_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_ordCompl_two_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_odd_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_two_mul_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_ordCompl_two_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_odd_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_two_mul_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_ordCompl_two_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordCompl_two_pow_mul_arm2Only_Ioc
