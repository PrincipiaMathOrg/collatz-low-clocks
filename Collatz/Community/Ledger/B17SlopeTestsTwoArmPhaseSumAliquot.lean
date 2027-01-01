import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumMaxPrimeFac

/-!
# B17 slope tests: aliquot (proper-divisor) sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius, square-root, base-two logarithm,
bit-length, distinct-prime-factor, prime-factor-list length,
least-prime-factor, 2-adic multiplicity, odd-part, 2-part,
radical and largest-prime-factor algebra of arbitrary
nonnegative weights over each arm phase in a horizon window.
Here are the aliquot identities: the proper-divisor sum plus
the weight recovers the divisor sum, prime weights recover
the cardinality, cardinality below the sum for weights at
least two, the cardinality-times-bound estimate, exact
recovery on powers of two, domination by the divisor sum,
constant powers of two, vanishing on weights at most one,
and constant prime powers.  Weights `f` are
arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem aliquot_prime_eq {p : ℕ} (hp : p.Prime) :
    (∑ d ∈ Nat.properDivisors p, d) = 1 := by
  rw [hp.properDivisors]
  simp

private theorem one_le_aliquot_of_two_le {n : ℕ}
    (hn : 2 ≤ n) :
    1 ≤ ∑ d ∈ Nat.properDivisors n, d := by
  have h1 : 1 ∈ Nat.properDivisors n :=
    Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
  exact Finset.single_le_sum (fun d _ => Nat.zero_le d) h1

private theorem aliquot_two_pow_eq (c : ℕ) :
    (∑ d ∈ Nat.properDivisors (2 ^ c), d) = 2 ^ c - 1 := by
  have h := Nat.sum_divisors_eq_sum_properDivisors_add_self
    (n := 2 ^ c)
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map] at h
  simp only [Function.Embedding.coeFn_mk] at h
  have key : ∀ m : ℕ,
      (∑ i ∈ Finset.range (m + 1), 2 ^ i) =
        2 ^ (m + 1) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpos : 0 < 2 ^ (m + 1) := by positivity
      omega
  rw [key c] at h
  have hpos : 0 < 2 ^ c := by positivity
  have h2 : 2 ^ (c + 1) = 2 * 2 ^ c := by
    rw [pow_succ]; ring
  omega

private theorem aliquot_eq_zero_of_le_one {n : ℕ}
    (h : n ≤ 1) :
    (∑ d ∈ Nat.properDivisors n, d) = 0 := by
  interval_cases n
  · rw [Nat.properDivisors_zero]; simp
  · rw [Nat.properDivisors_one]; simp

private theorem aliquot_prime_pow_eq {q c : ℕ}
    (hq : q.Prime) :
    (∑ d ∈ Nat.properDivisors (q ^ c), d) =
      ∑ i ∈ Finset.range c, q ^ i := by
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self
    (n := q ^ c)
  rw [Nat.divisors_prime_pow hq, Finset.sum_map] at hdiv
  simp only [Function.Embedding.coeFn_mk] at hdiv
  rw [Finset.sum_range_succ] at hdiv
  omega

/-- Generic: aliquot sum plus weight sum recovers the
divisor sum over a phase. -/
theorem sum_aliquot_add_self_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.properDivisors (f L), d) +
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (f L), d := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun L _ =>
    (Nat.sum_divisors_eq_sum_properDivisors_add_self).symm

/-- Generic: prime weights recover the cardinality under
the aliquot sum over a phase. -/
theorem sum_aliquot_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.properDivisors (f L), d) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_congr rfl fun L hL =>
    aliquot_prime_eq (h L hL)

/-- Generic: cardinality is at most the aliquot sum for
weights at least two over a phase. -/
theorem card_le_sum_aliquot_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      2 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.properDivisors (f L), d := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    one_le_aliquot_of_two_le (h L hL)

/-- Generic: aliquot sum over a phase is at most
cardinality times a bound. -/
theorem sum_aliquot_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (∑ d ∈ Nat.properDivisors (f L), d) ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.properDivisors (f L), d) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          ∑ d ∈ Nat.properDivisors (f L), d)
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum fun L hL => h L hL
    _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: aliquot sum of powers of two recovers the
shifted weight sum over a phase. -/
theorem sum_aliquot_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.properDivisors (2 ^ (f L)), d) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (2 ^ (f L) - 1) :=
  Finset.sum_congr rfl fun L _ => aliquot_two_pow_eq (f L)

/-- Generic: aliquot sum is dominated by the divisor sum
over a phase. -/
theorem sum_aliquot_le_sum_divisors_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.properDivisors (f L), d) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (f L), d :=
  Finset.sum_le_sum fun L _ => by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact Nat.le_add_right _ _

/-- Generic: a constant power of two recovers cardinality
times the shifted power under the aliquot sum over a
phase. -/
theorem sum_aliquot_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.properDivisors (2 ^ c), d) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (2 ^ c - 1) := by
  rw [aliquot_two_pow_eq c]
  rw [Finset.sum_const, smul_eq_mul]

/-- Generic: aliquot sum vanishes on weights at most one
over a phase. -/
theorem sum_aliquot_eq_zero_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ 1) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.properDivisors (f L), d) = 0 :=
  Finset.sum_eq_zero fun L hL =>
    aliquot_eq_zero_of_le_one (h L hL)

/-- Generic: a constant prime power recovers cardinality
times the geometric sum under the aliquot sum over a
phase. -/
theorem sum_aliquot_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.properDivisors (q ^ c), d) =
      (Finset.filter p (Finset.Ioc J K)).card *
        ∑ i ∈ Finset.range c, q ^ i := by
  rw [aliquot_prime_pow_eq hq]
  rw [Finset.sum_const, smul_eq_mul]


/-- sum_aliquot_add_self_arm1_Ioc. -/
theorem sum_aliquot_add_self_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) + (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_add_self_filter_Ioc

/-- sum_aliquot_prime_arm1_Ioc. -/
theorem sum_aliquot_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_aliquot_prime_filter_Ioc h

/-- card_le_sum_aliquot_arm1_Ioc. -/
theorem card_le_sum_aliquot_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) :=
  card_le_sum_aliquot_filter_Ioc h

/-- sum_aliquot_le_card_mul_arm1_Ioc. -/
theorem sum_aliquot_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_aliquot_le_card_mul_filter_Ioc h

/-- sum_aliquot_two_pow_arm1_Ioc. -/
theorem sum_aliquot_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ (f L)), d) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (2 ^ (f L) - 1) :=
  sum_aliquot_two_pow_filter_Ioc

/-- sum_aliquot_le_sum_divisors_arm1_Ioc. -/
theorem sum_aliquot_le_sum_divisors_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_le_sum_divisors_filter_Ioc

/-- sum_aliquot_two_pow_const_arm1_Ioc. -/
theorem sum_aliquot_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ c), d) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (2 ^ c - 1) :=
  sum_aliquot_two_pow_const_filter_Ioc

/-- sum_aliquot_eq_zero_arm1_Ioc. -/
theorem sum_aliquot_eq_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = 0 :=
  sum_aliquot_eq_zero_filter_Ioc h

/-- sum_aliquot_prime_pow_const_arm1_Ioc. -/
theorem sum_aliquot_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (q ^ c), d) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range c, q ^ i :=
  sum_aliquot_prime_pow_const_filter_Ioc hq

/-- sum_aliquot_add_self_arm2_Ioc. -/
theorem sum_aliquot_add_self_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) + (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_add_self_filter_Ioc

/-- sum_aliquot_prime_arm2_Ioc. -/
theorem sum_aliquot_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_aliquot_prime_filter_Ioc h

/-- card_le_sum_aliquot_arm2_Ioc. -/
theorem card_le_sum_aliquot_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) :=
  card_le_sum_aliquot_filter_Ioc h

/-- sum_aliquot_le_card_mul_arm2_Ioc. -/
theorem sum_aliquot_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_aliquot_le_card_mul_filter_Ioc h

/-- sum_aliquot_two_pow_arm2_Ioc. -/
theorem sum_aliquot_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ (f L)), d) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (2 ^ (f L) - 1) :=
  sum_aliquot_two_pow_filter_Ioc

/-- sum_aliquot_le_sum_divisors_arm2_Ioc. -/
theorem sum_aliquot_le_sum_divisors_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_le_sum_divisors_filter_Ioc

/-- sum_aliquot_two_pow_const_arm2_Ioc. -/
theorem sum_aliquot_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ c), d) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (2 ^ c - 1) :=
  sum_aliquot_two_pow_const_filter_Ioc

/-- sum_aliquot_eq_zero_arm2_Ioc. -/
theorem sum_aliquot_eq_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = 0 :=
  sum_aliquot_eq_zero_filter_Ioc h

/-- sum_aliquot_prime_pow_const_arm2_Ioc. -/
theorem sum_aliquot_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (q ^ c), d) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range c, q ^ i :=
  sum_aliquot_prime_pow_const_filter_Ioc hq

/-- sum_aliquot_add_self_either_Ioc. -/
theorem sum_aliquot_add_self_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) + (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_add_self_filter_Ioc

/-- sum_aliquot_prime_either_Ioc. -/
theorem sum_aliquot_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_aliquot_prime_filter_Ioc h

/-- card_le_sum_aliquot_either_Ioc. -/
theorem card_le_sum_aliquot_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) :=
  card_le_sum_aliquot_filter_Ioc h

/-- sum_aliquot_le_card_mul_either_Ioc. -/
theorem sum_aliquot_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_aliquot_le_card_mul_filter_Ioc h

/-- sum_aliquot_two_pow_either_Ioc. -/
theorem sum_aliquot_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ (f L)), d) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L) - 1) :=
  sum_aliquot_two_pow_filter_Ioc

/-- sum_aliquot_le_sum_divisors_either_Ioc. -/
theorem sum_aliquot_le_sum_divisors_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_le_sum_divisors_filter_Ioc

/-- sum_aliquot_two_pow_const_either_Ioc. -/
theorem sum_aliquot_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ c), d) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (2 ^ c - 1) :=
  sum_aliquot_two_pow_const_filter_Ioc

/-- sum_aliquot_eq_zero_either_Ioc. -/
theorem sum_aliquot_eq_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = 0 :=
  sum_aliquot_eq_zero_filter_Ioc h

/-- sum_aliquot_prime_pow_const_either_Ioc. -/
theorem sum_aliquot_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (q ^ c), d) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range c, q ^ i :=
  sum_aliquot_prime_pow_const_filter_Ioc hq

/-- sum_aliquot_add_self_both_Ioc. -/
theorem sum_aliquot_add_self_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) + (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_add_self_filter_Ioc

/-- sum_aliquot_prime_both_Ioc. -/
theorem sum_aliquot_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_aliquot_prime_filter_Ioc h

/-- card_le_sum_aliquot_both_Ioc. -/
theorem card_le_sum_aliquot_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) :=
  card_le_sum_aliquot_filter_Ioc h

/-- sum_aliquot_le_card_mul_both_Ioc. -/
theorem sum_aliquot_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_aliquot_le_card_mul_filter_Ioc h

/-- sum_aliquot_two_pow_both_Ioc. -/
theorem sum_aliquot_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ (f L)), d) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L) - 1) :=
  sum_aliquot_two_pow_filter_Ioc

/-- sum_aliquot_le_sum_divisors_both_Ioc. -/
theorem sum_aliquot_le_sum_divisors_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_le_sum_divisors_filter_Ioc

/-- sum_aliquot_two_pow_const_both_Ioc. -/
theorem sum_aliquot_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ c), d) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (2 ^ c - 1) :=
  sum_aliquot_two_pow_const_filter_Ioc

/-- sum_aliquot_eq_zero_both_Ioc. -/
theorem sum_aliquot_eq_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = 0 :=
  sum_aliquot_eq_zero_filter_Ioc h

/-- sum_aliquot_prime_pow_const_both_Ioc. -/
theorem sum_aliquot_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (q ^ c), d) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range c, q ^ i :=
  sum_aliquot_prime_pow_const_filter_Ioc hq

/-- sum_aliquot_add_self_neither_Ioc. -/
theorem sum_aliquot_add_self_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) + (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_add_self_filter_Ioc

/-- sum_aliquot_prime_neither_Ioc. -/
theorem sum_aliquot_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_aliquot_prime_filter_Ioc h

/-- card_le_sum_aliquot_neither_Ioc. -/
theorem card_le_sum_aliquot_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) :=
  card_le_sum_aliquot_filter_Ioc h

/-- sum_aliquot_le_card_mul_neither_Ioc. -/
theorem sum_aliquot_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_aliquot_le_card_mul_filter_Ioc h

/-- sum_aliquot_two_pow_neither_Ioc. -/
theorem sum_aliquot_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ (f L)), d) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L) - 1) :=
  sum_aliquot_two_pow_filter_Ioc

/-- sum_aliquot_le_sum_divisors_neither_Ioc. -/
theorem sum_aliquot_le_sum_divisors_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_le_sum_divisors_filter_Ioc

/-- sum_aliquot_two_pow_const_neither_Ioc. -/
theorem sum_aliquot_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ c), d) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (2 ^ c - 1) :=
  sum_aliquot_two_pow_const_filter_Ioc

/-- sum_aliquot_eq_zero_neither_Ioc. -/
theorem sum_aliquot_eq_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = 0 :=
  sum_aliquot_eq_zero_filter_Ioc h

/-- sum_aliquot_prime_pow_const_neither_Ioc. -/
theorem sum_aliquot_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (q ^ c), d) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range c, q ^ i :=
  sum_aliquot_prime_pow_const_filter_Ioc hq

/-- sum_aliquot_add_self_exactlyOne_Ioc. -/
theorem sum_aliquot_add_self_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) + (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_add_self_filter_Ioc

/-- sum_aliquot_prime_exactlyOne_Ioc. -/
theorem sum_aliquot_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_aliquot_prime_filter_Ioc h

/-- card_le_sum_aliquot_exactlyOne_Ioc. -/
theorem card_le_sum_aliquot_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) :=
  card_le_sum_aliquot_filter_Ioc h

/-- sum_aliquot_le_card_mul_exactlyOne_Ioc. -/
theorem sum_aliquot_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_aliquot_le_card_mul_filter_Ioc h

/-- sum_aliquot_two_pow_exactlyOne_Ioc. -/
theorem sum_aliquot_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ (f L)), d) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L) - 1) :=
  sum_aliquot_two_pow_filter_Ioc

/-- sum_aliquot_le_sum_divisors_exactlyOne_Ioc. -/
theorem sum_aliquot_le_sum_divisors_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_le_sum_divisors_filter_Ioc

/-- sum_aliquot_two_pow_const_exactlyOne_Ioc. -/
theorem sum_aliquot_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ c), d) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (2 ^ c - 1) :=
  sum_aliquot_two_pow_const_filter_Ioc

/-- sum_aliquot_eq_zero_exactlyOne_Ioc. -/
theorem sum_aliquot_eq_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = 0 :=
  sum_aliquot_eq_zero_filter_Ioc h

/-- sum_aliquot_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_aliquot_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (q ^ c), d) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range c, q ^ i :=
  sum_aliquot_prime_pow_const_filter_Ioc hq

/-- sum_aliquot_add_self_arm1Only_Ioc. -/
theorem sum_aliquot_add_self_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) + (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_add_self_filter_Ioc

/-- sum_aliquot_prime_arm1Only_Ioc. -/
theorem sum_aliquot_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_aliquot_prime_filter_Ioc h

/-- card_le_sum_aliquot_arm1Only_Ioc. -/
theorem card_le_sum_aliquot_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) :=
  card_le_sum_aliquot_filter_Ioc h

/-- sum_aliquot_le_card_mul_arm1Only_Ioc. -/
theorem sum_aliquot_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_aliquot_le_card_mul_filter_Ioc h

/-- sum_aliquot_two_pow_arm1Only_Ioc. -/
theorem sum_aliquot_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ (f L)), d) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L) - 1) :=
  sum_aliquot_two_pow_filter_Ioc

/-- sum_aliquot_le_sum_divisors_arm1Only_Ioc. -/
theorem sum_aliquot_le_sum_divisors_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_le_sum_divisors_filter_Ioc

/-- sum_aliquot_two_pow_const_arm1Only_Ioc. -/
theorem sum_aliquot_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ c), d) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (2 ^ c - 1) :=
  sum_aliquot_two_pow_const_filter_Ioc

/-- sum_aliquot_eq_zero_arm1Only_Ioc. -/
theorem sum_aliquot_eq_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = 0 :=
  sum_aliquot_eq_zero_filter_Ioc h

/-- sum_aliquot_prime_pow_const_arm1Only_Ioc. -/
theorem sum_aliquot_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (q ^ c), d) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range c, q ^ i :=
  sum_aliquot_prime_pow_const_filter_Ioc hq

/-- sum_aliquot_add_self_arm2Only_Ioc. -/
theorem sum_aliquot_add_self_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) + (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_add_self_filter_Ioc

/-- sum_aliquot_prime_arm2Only_Ioc. -/
theorem sum_aliquot_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_aliquot_prime_filter_Ioc h

/-- card_le_sum_aliquot_arm2Only_Ioc. -/
theorem card_le_sum_aliquot_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) :=
  card_le_sum_aliquot_filter_Ioc h

/-- sum_aliquot_le_card_mul_arm2Only_Ioc. -/
theorem sum_aliquot_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_aliquot_le_card_mul_filter_Ioc h

/-- sum_aliquot_two_pow_arm2Only_Ioc. -/
theorem sum_aliquot_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ (f L)), d) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L) - 1) :=
  sum_aliquot_two_pow_filter_Ioc

/-- sum_aliquot_le_sum_divisors_arm2Only_Ioc. -/
theorem sum_aliquot_le_sum_divisors_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (f L), d :=
  sum_aliquot_le_sum_divisors_filter_Ioc

/-- sum_aliquot_two_pow_const_arm2Only_Ioc. -/
theorem sum_aliquot_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (2 ^ c), d) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (2 ^ c - 1) :=
  sum_aliquot_two_pow_const_filter_Ioc

/-- sum_aliquot_eq_zero_arm2Only_Ioc. -/
theorem sum_aliquot_eq_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.properDivisors (f L), d)) = 0 :=
  sum_aliquot_eq_zero_filter_Ioc h

/-- sum_aliquot_prime_pow_const_arm2Only_Ioc. -/
theorem sum_aliquot_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.properDivisors (q ^ c), d) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range c, q ^ i :=
  sum_aliquot_prime_pow_const_filter_Ioc hq


end B17SlopeTests

#print axioms B17SlopeTests.sum_aliquot_add_self_filter_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_aliquot_filter_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_sum_divisors_filter_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_aliquot_eq_zero_filter_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_aliquot_add_self_arm1_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_aliquot_arm1_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_sum_divisors_arm1_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_aliquot_eq_zero_arm1_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_aliquot_add_self_arm2_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_aliquot_arm2_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_sum_divisors_arm2_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_aliquot_eq_zero_arm2_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_aliquot_add_self_either_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_aliquot_either_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_sum_divisors_either_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_aliquot_eq_zero_either_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_aliquot_add_self_both_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_aliquot_both_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_sum_divisors_both_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_aliquot_eq_zero_both_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_aliquot_add_self_neither_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_aliquot_neither_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_sum_divisors_neither_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_aliquot_eq_zero_neither_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_aliquot_add_self_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_aliquot_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_sum_divisors_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_aliquot_eq_zero_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_aliquot_add_self_arm1Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_aliquot_arm1Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_sum_divisors_arm1Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_eq_zero_arm1Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_add_self_arm2Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_aliquot_arm2Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_le_sum_divisors_arm2Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_eq_zero_arm2Only_Ioc

#print axioms B17SlopeTests.sum_aliquot_prime_pow_const_arm2Only_Ioc
