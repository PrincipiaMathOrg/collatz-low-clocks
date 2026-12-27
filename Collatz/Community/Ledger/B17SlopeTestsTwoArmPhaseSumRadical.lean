import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumOrdProj

/-!
# B17 slope tests: radical sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius, square-root, base-two logarithm,
bit-length, distinct-prime-factor, prime-factor-list length,
least-prime-factor, 2-adic multiplicity, odd-part and 2-part
algebra of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the radical
(`UniqueFactorizationMonoid.radical`, product of distinct
prime factors) identities: domination by the weight sum for
nonzero weights, exact recovery on prime weights, cardinality
below the sum, the cardinality-times-bound estimate,
invariance under positive powers, multiplicativity on
coprime products of nonzero weights, constant prime powers,
idempotence, and cardinality recovery on weights at most
one.  Weights `f` are arbitrary; this is not another fixed
moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical
open UniqueFactorizationMonoid

private theorem radical_le_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    radical n ≤ n := by
  rw [Nat.radical_eq_prod_primeFactors]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    (Nat.prod_primeFactors_dvd n)

private theorem radical_prime_eq {p : ℕ} (hp : p.Prime) :
    radical p = p := by
  rw [Nat.radical_eq_prod_primeFactors, hp.primeFactors]
  simp

private theorem radical_pow_eq {n c : ℕ} (hc : c ≠ 0) :
    radical (n ^ c) = radical n := by
  rw [Nat.radical_eq_prod_primeFactors,
    Nat.radical_eq_prod_primeFactors, Nat.primeFactors_pow n hc]

private theorem radical_mul_coprime_eq {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : Nat.Coprime a b) :
    radical (a * b) = radical a * radical b := by
  rw [Nat.radical_eq_prod_primeFactors,
    Nat.radical_eq_prod_primeFactors,
    Nat.radical_eq_prod_primeFactors,
    Nat.primeFactors_mul ha hb,
    Finset.prod_union h.disjoint_primeFactors]

private theorem radical_prime_pow_eq {p c : ℕ}
    (hp : p.Prime) (hc : c ≠ 0) : radical (p ^ c) = p := by
  rw [Nat.radical_eq_prod_primeFactors,
    Nat.primeFactors_prime_pow hc hp]
  simp

private theorem radical_radical_eq (n : ℕ) :
    radical (radical n) = radical n := by
  calc radical (radical n)
      = ∏ p ∈ (radical n).primeFactors, p :=
        Nat.radical_eq_prod_primeFactors
    _ = ∏ p ∈ n.primeFactors, p := by
        rw [Nat.primeFactors_radical]
    _ = radical n := Nat.radical_eq_prod_primeFactors.symm

/-- Generic: radical sum over a phase is at most
the weight sum for nonzero weights. -/
theorem sum_radical_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L hL => radical_le_of_ne_zero (h L hL)

/-- Generic: radical recovers the weight sum on
prime weights over a phase. -/
theorem sum_radical_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical (f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_congr rfl fun L hL => radical_prime_eq (h L hL)

/-- Generic: cardinality is at most the radical
sum over a phase. -/
theorem card_le_sum_radical_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical (f L) := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L _ => Nat.radical_pos (f L)

/-- Generic: radical sum over a phase is at most
cardinality times a bound. -/
theorem sum_radical_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      radical (f L) ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          radical (f L))
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum fun L hL => h L hL
    _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: radical is invariant under positive
powers over a phase. -/
theorem sum_radical_pow_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ}
    (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical ((f L) ^ c)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical (f L) :=
  Finset.sum_congr rfl fun L _ => radical_pow_eq hc

/-- Generic: radical is multiplicative on coprime
products of nonzero weights over a phase. -/
theorem sum_radical_mul_coprime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0)
    (hg : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      g L ≠ 0)
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      Nat.Coprime (f L) (g L)) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical ((f L) * (g L))) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical (f L) * radical (g L) :=
  Finset.sum_congr rfl fun L hL =>
    radical_mul_coprime_eq (hf L hL) (hg L hL) (h L hL)

/-- Generic: a constant prime power recovers
cardinality times the prime under radical over a phase. -/
theorem sum_radical_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ}
    (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical (q ^ c)) =
      (Finset.filter p (Finset.Ioc J K)).card * q := by
  rw [radical_prime_pow_eq hq hc]
  rw [Finset.sum_const, smul_eq_mul]

/-- Generic: radical is idempotent over a phase. -/
theorem sum_radical_radical_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical (radical (f L))) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical (f L) :=
  Finset.sum_congr rfl fun L _ => radical_radical_eq (f L)

/-- Generic: radical recovers cardinality on
weights at most one over a phase. -/
theorem sum_radical_le_one_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ 1) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        radical (f L)) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          radical (f L))
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 :=
        Finset.sum_congr rfl fun L hL =>
          Nat.radical_eq_one_iff.mpr (h L hL)
    _ = (Finset.filter p (Finset.Ioc J K)).card := by
        simp


/-- sum_radical_le_arm1_Ioc. -/
theorem sum_radical_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_le_filter_Ioc h

/-- sum_radical_prime_arm1_Ioc. -/
theorem sum_radical_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_prime_filter_Ioc h

/-- card_le_sum_radical_arm1_Ioc. -/
theorem card_le_sum_radical_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  card_le_sum_radical_filter_Ioc

/-- sum_radical_le_card_mul_arm1_Ioc. -/
theorem sum_radical_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_radical_le_card_mul_filter_Ioc h

/-- sum_radical_pow_arm1_Ioc. -/
theorem sum_radical_pow_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_pow_filter_Ioc hc

/-- sum_radical_mul_coprime_arm1_Ioc. -/
theorem sum_radical_mul_coprime_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (f L) * radical (g L) :=
  sum_radical_mul_coprime_filter_Ioc hf hg h

/-- sum_radical_prime_pow_const_arm1_Ioc. -/
theorem sum_radical_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (q ^ c)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_radical_prime_pow_const_filter_Ioc hq hc

/-- sum_radical_radical_arm1_Ioc. -/
theorem sum_radical_radical_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (radical (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_radical_filter_Ioc

/-- sum_radical_le_one_arm1_Ioc. -/
theorem sum_radical_le_one_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), radical (f L)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_radical_le_one_filter_Ioc h

/-- sum_radical_le_arm2_Ioc. -/
theorem sum_radical_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_le_filter_Ioc h

/-- sum_radical_prime_arm2_Ioc. -/
theorem sum_radical_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_prime_filter_Ioc h

/-- card_le_sum_radical_arm2_Ioc. -/
theorem card_le_sum_radical_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  card_le_sum_radical_filter_Ioc

/-- sum_radical_le_card_mul_arm2_Ioc. -/
theorem sum_radical_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_radical_le_card_mul_filter_Ioc h

/-- sum_radical_pow_arm2_Ioc. -/
theorem sum_radical_pow_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_pow_filter_Ioc hc

/-- sum_radical_mul_coprime_arm2_Ioc. -/
theorem sum_radical_mul_coprime_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (f L) * radical (g L) :=
  sum_radical_mul_coprime_filter_Ioc hf hg h

/-- sum_radical_prime_pow_const_arm2_Ioc. -/
theorem sum_radical_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (q ^ c)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_radical_prime_pow_const_filter_Ioc hq hc

/-- sum_radical_radical_arm2_Ioc. -/
theorem sum_radical_radical_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (radical (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_radical_filter_Ioc

/-- sum_radical_le_one_arm2_Ioc. -/
theorem sum_radical_le_one_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), radical (f L)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_radical_le_one_filter_Ioc h

/-- sum_radical_le_either_Ioc. -/
theorem sum_radical_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_le_filter_Ioc h

/-- sum_radical_prime_either_Ioc. -/
theorem sum_radical_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_prime_filter_Ioc h

/-- card_le_sum_radical_either_Ioc. -/
theorem card_le_sum_radical_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  card_le_sum_radical_filter_Ioc

/-- sum_radical_le_card_mul_either_Ioc. -/
theorem sum_radical_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_radical_le_card_mul_filter_Ioc h

/-- sum_radical_pow_either_Ioc. -/
theorem sum_radical_pow_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_pow_filter_Ioc hc

/-- sum_radical_mul_coprime_either_Ioc. -/
theorem sum_radical_mul_coprime_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L)) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (f L) * radical (g L) :=
  sum_radical_mul_coprime_filter_Ioc hf hg h

/-- sum_radical_prime_pow_const_either_Ioc. -/
theorem sum_radical_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (q ^ c)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_radical_prime_pow_const_filter_Ioc hq hc

/-- sum_radical_radical_either_Ioc. -/
theorem sum_radical_radical_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (radical (f L))) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_radical_filter_Ioc

/-- sum_radical_le_one_either_Ioc. -/
theorem sum_radical_le_one_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), radical (f L)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_radical_le_one_filter_Ioc h

/-- sum_radical_le_both_Ioc. -/
theorem sum_radical_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_le_filter_Ioc h

/-- sum_radical_prime_both_Ioc. -/
theorem sum_radical_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_prime_filter_Ioc h

/-- card_le_sum_radical_both_Ioc. -/
theorem card_le_sum_radical_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  card_le_sum_radical_filter_Ioc

/-- sum_radical_le_card_mul_both_Ioc. -/
theorem sum_radical_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_radical_le_card_mul_filter_Ioc h

/-- sum_radical_pow_both_Ioc. -/
theorem sum_radical_pow_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_pow_filter_Ioc hc

/-- sum_radical_mul_coprime_both_Ioc. -/
theorem sum_radical_mul_coprime_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L)) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (f L) * radical (g L) :=
  sum_radical_mul_coprime_filter_Ioc hf hg h

/-- sum_radical_prime_pow_const_both_Ioc. -/
theorem sum_radical_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (q ^ c)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_radical_prime_pow_const_filter_Ioc hq hc

/-- sum_radical_radical_both_Ioc. -/
theorem sum_radical_radical_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (radical (f L))) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_radical_filter_Ioc

/-- sum_radical_le_one_both_Ioc. -/
theorem sum_radical_le_one_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), radical (f L)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_radical_le_one_filter_Ioc h

/-- sum_radical_le_neither_Ioc. -/
theorem sum_radical_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_le_filter_Ioc h

/-- sum_radical_prime_neither_Ioc. -/
theorem sum_radical_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_prime_filter_Ioc h

/-- card_le_sum_radical_neither_Ioc. -/
theorem card_le_sum_radical_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  card_le_sum_radical_filter_Ioc

/-- sum_radical_le_card_mul_neither_Ioc. -/
theorem sum_radical_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_radical_le_card_mul_filter_Ioc h

/-- sum_radical_pow_neither_Ioc. -/
theorem sum_radical_pow_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_pow_filter_Ioc hc

/-- sum_radical_mul_coprime_neither_Ioc. -/
theorem sum_radical_mul_coprime_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L)) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (f L) * radical (g L) :=
  sum_radical_mul_coprime_filter_Ioc hf hg h

/-- sum_radical_prime_pow_const_neither_Ioc. -/
theorem sum_radical_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (q ^ c)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_radical_prime_pow_const_filter_Ioc hq hc

/-- sum_radical_radical_neither_Ioc. -/
theorem sum_radical_radical_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (radical (f L))) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_radical_filter_Ioc

/-- sum_radical_le_one_neither_Ioc. -/
theorem sum_radical_le_one_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), radical (f L)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_radical_le_one_filter_Ioc h

/-- sum_radical_le_exactlyOne_Ioc. -/
theorem sum_radical_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_le_filter_Ioc h

/-- sum_radical_prime_exactlyOne_Ioc. -/
theorem sum_radical_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_prime_filter_Ioc h

/-- card_le_sum_radical_exactlyOne_Ioc. -/
theorem card_le_sum_radical_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  card_le_sum_radical_filter_Ioc

/-- sum_radical_le_card_mul_exactlyOne_Ioc. -/
theorem sum_radical_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_radical_le_card_mul_filter_Ioc h

/-- sum_radical_pow_exactlyOne_Ioc. -/
theorem sum_radical_pow_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_pow_filter_Ioc hc

/-- sum_radical_mul_coprime_exactlyOne_Ioc. -/
theorem sum_radical_mul_coprime_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L)) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (f L) * radical (g L) :=
  sum_radical_mul_coprime_filter_Ioc hf hg h

/-- sum_radical_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_radical_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (q ^ c)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_radical_prime_pow_const_filter_Ioc hq hc

/-- sum_radical_radical_exactlyOne_Ioc. -/
theorem sum_radical_radical_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (radical (f L))) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_radical_filter_Ioc

/-- sum_radical_le_one_exactlyOne_Ioc. -/
theorem sum_radical_le_one_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), radical (f L)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_radical_le_one_filter_Ioc h

/-- sum_radical_le_arm1Only_Ioc. -/
theorem sum_radical_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_le_filter_Ioc h

/-- sum_radical_prime_arm1Only_Ioc. -/
theorem sum_radical_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_prime_filter_Ioc h

/-- card_le_sum_radical_arm1Only_Ioc. -/
theorem card_le_sum_radical_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  card_le_sum_radical_filter_Ioc

/-- sum_radical_le_card_mul_arm1Only_Ioc. -/
theorem sum_radical_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_radical_le_card_mul_filter_Ioc h

/-- sum_radical_pow_arm1Only_Ioc. -/
theorem sum_radical_pow_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_pow_filter_Ioc hc

/-- sum_radical_mul_coprime_arm1Only_Ioc. -/
theorem sum_radical_mul_coprime_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L) * radical (g L) :=
  sum_radical_mul_coprime_filter_Ioc hf hg h

/-- sum_radical_prime_pow_const_arm1Only_Ioc. -/
theorem sum_radical_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (q ^ c)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_radical_prime_pow_const_filter_Ioc hq hc

/-- sum_radical_radical_arm1Only_Ioc. -/
theorem sum_radical_radical_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (radical (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_radical_filter_Ioc

/-- sum_radical_le_one_arm1Only_Ioc. -/
theorem sum_radical_le_one_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_radical_le_one_filter_Ioc h

/-- sum_radical_le_arm2Only_Ioc. -/
theorem sum_radical_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_le_filter_Ioc h

/-- sum_radical_prime_arm2Only_Ioc. -/
theorem sum_radical_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_radical_prime_filter_Ioc h

/-- card_le_sum_radical_arm2Only_Ioc. -/
theorem card_le_sum_radical_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  card_le_sum_radical_filter_Ioc

/-- sum_radical_le_card_mul_arm2Only_Ioc. -/
theorem sum_radical_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_radical_le_card_mul_filter_Ioc h

/-- sum_radical_pow_arm2Only_Ioc. -/
theorem sum_radical_pow_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_pow_filter_Ioc hc

/-- sum_radical_mul_coprime_arm2Only_Ioc. -/
theorem sum_radical_mul_coprime_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L) * radical (g L) :=
  sum_radical_mul_coprime_filter_Ioc hf hg h

/-- sum_radical_prime_pow_const_arm2Only_Ioc. -/
theorem sum_radical_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (q ^ c)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_radical_prime_pow_const_filter_Ioc hq hc

/-- sum_radical_radical_arm2Only_Ioc. -/
theorem sum_radical_radical_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (radical (f L))) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L) :=
  sum_radical_radical_filter_Ioc

/-- sum_radical_le_one_arm2Only_Ioc. -/
theorem sum_radical_le_one_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), radical (f L)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_radical_le_one_filter_Ioc h


end B17SlopeTests

#print axioms B17SlopeTests.sum_radical_le_filter_Ioc

#print axioms B17SlopeTests.sum_radical_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_radical_filter_Ioc

#print axioms B17SlopeTests.sum_radical_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_radical_pow_filter_Ioc

#print axioms B17SlopeTests.sum_radical_mul_coprime_filter_Ioc

#print axioms B17SlopeTests.sum_radical_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_radical_radical_filter_Ioc

#print axioms B17SlopeTests.sum_radical_le_one_filter_Ioc

#print axioms B17SlopeTests.sum_radical_le_arm1_Ioc

#print axioms B17SlopeTests.sum_radical_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_radical_arm1_Ioc

#print axioms B17SlopeTests.sum_radical_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_radical_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_radical_mul_coprime_arm1_Ioc

#print axioms B17SlopeTests.sum_radical_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_radical_radical_arm1_Ioc

#print axioms B17SlopeTests.sum_radical_le_one_arm1_Ioc

#print axioms B17SlopeTests.sum_radical_le_arm2_Ioc

#print axioms B17SlopeTests.sum_radical_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_radical_arm2_Ioc

#print axioms B17SlopeTests.sum_radical_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_radical_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_radical_mul_coprime_arm2_Ioc

#print axioms B17SlopeTests.sum_radical_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_radical_radical_arm2_Ioc

#print axioms B17SlopeTests.sum_radical_le_one_arm2_Ioc

#print axioms B17SlopeTests.sum_radical_le_either_Ioc

#print axioms B17SlopeTests.sum_radical_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_radical_either_Ioc

#print axioms B17SlopeTests.sum_radical_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_radical_pow_either_Ioc

#print axioms B17SlopeTests.sum_radical_mul_coprime_either_Ioc

#print axioms B17SlopeTests.sum_radical_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_radical_radical_either_Ioc

#print axioms B17SlopeTests.sum_radical_le_one_either_Ioc

#print axioms B17SlopeTests.sum_radical_le_both_Ioc

#print axioms B17SlopeTests.sum_radical_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_radical_both_Ioc

#print axioms B17SlopeTests.sum_radical_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_radical_pow_both_Ioc

#print axioms B17SlopeTests.sum_radical_mul_coprime_both_Ioc

#print axioms B17SlopeTests.sum_radical_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_radical_radical_both_Ioc

#print axioms B17SlopeTests.sum_radical_le_one_both_Ioc

#print axioms B17SlopeTests.sum_radical_le_neither_Ioc

#print axioms B17SlopeTests.sum_radical_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_radical_neither_Ioc

#print axioms B17SlopeTests.sum_radical_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_radical_pow_neither_Ioc

#print axioms B17SlopeTests.sum_radical_mul_coprime_neither_Ioc

#print axioms B17SlopeTests.sum_radical_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_radical_radical_neither_Ioc

#print axioms B17SlopeTests.sum_radical_le_one_neither_Ioc

#print axioms B17SlopeTests.sum_radical_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_radical_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_radical_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_radical_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_radical_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_radical_mul_coprime_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_radical_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_radical_radical_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_radical_le_one_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_radical_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_radical_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_radical_arm1Only_Ioc

#print axioms B17SlopeTests.sum_radical_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_radical_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_radical_mul_coprime_arm1Only_Ioc

#print axioms B17SlopeTests.sum_radical_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_radical_radical_arm1Only_Ioc

#print axioms B17SlopeTests.sum_radical_le_one_arm1Only_Ioc

#print axioms B17SlopeTests.sum_radical_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_radical_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_radical_arm2Only_Ioc

#print axioms B17SlopeTests.sum_radical_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_radical_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_radical_mul_coprime_arm2Only_Ioc

#print axioms B17SlopeTests.sum_radical_prime_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_radical_radical_arm2Only_Ioc

#print axioms B17SlopeTests.sum_radical_le_one_arm2Only_Ioc
