import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumOrdCompl

/-!
# B17 slope tests: 2-part sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius, square-root, base-two logarithm,
bit-length, distinct-prime-factor, prime-factor-list length,
least-prime-factor, 2-adic multiplicity and odd-part algebra
of arbitrary nonnegative weights over each arm phase in a
horizon window.  Here are the 2-part (`ordProj[2]`)
identities: domination by the weight sum for nonzero
weights, exact cardinality recovery on odd weights, doubling,
cardinality below the sum, the cardinality-times-bound
estimate, power scaling, multiplicativity on products of
nonzero weights, constant powers of two, and recovery of every
weight as 2-part times odd part.  Weights `f` are arbitrary;
this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem ordProj_two_pow_eq (c : ℕ) :
    ordProj[2] (2 ^ c) = 2 ^ c := by
  show 2 ^ ((2 ^ c).factorization 2) = 2 ^ c
  rw [Nat.Prime.factorization_pow Nat.prime_two]
  simp

private theorem ordProj_two_eq_one_of_odd {n : ℕ}
    (h : ¬ 2 ∣ n) : ordProj[2] n = 1 := by
  show 2 ^ (n.factorization 2) = 1
  rw [Nat.factorization_eq_zero_of_not_dvd h]
  simp

private theorem ordProj_two_zero : ordProj[2] (0 : ℕ) = 1 := by
  show 2 ^ ((0 : ℕ).factorization 2) = 1
  simp

private theorem ordProj_two_pow (n c : ℕ) :
    ordProj[2] (n ^ c) = (ordProj[2] n) ^ c := by
  induction c with
  | zero =>
      simp only [pow_zero]
      exact ordProj_two_eq_one_of_odd (by norm_num)
  | succ c ih =>
      by_cases hn : n = 0
      · subst hn
        simp only [pow_succ, zero_pow (Nat.succ_ne_zero c),
          ordProj_two_zero, one_pow, mul_one]
      · rw [pow_succ, Nat.ordProj_mul 2 (pow_ne_zero c hn) hn,
          ih, pow_succ]

private theorem ordProj_two_two_mul {n : ℕ} (hn : n ≠ 0) :
    ordProj[2] (2 * n) = 2 * ordProj[2] n := by
  rw [Nat.ordProj_mul 2 (by norm_num) hn]
  norm_num [ordProj_two_pow_eq 1]

/-- Generic: 2-part sum over a phase is at most
the weight sum for nonzero weights. -/
theorem sum_ordProj_two_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordProj[2] (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L hL => Nat.ordProj_le 2 (h L hL)

/-- Generic: 2-part recovers cardinality on odd
weights over a phase. -/
theorem sum_ordProj_two_odd_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordProj[2] (f L)) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          ordProj[2] (f L))
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 :=
        Finset.sum_congr rfl fun L hL =>
          ordProj_two_eq_one_of_odd (h L hL)
    _ = (Finset.filter p (Finset.Ioc J K)).card := by
        simp

/-- Generic: 2-part doubles under doubling of nonzero
weights over a phase. -/
theorem sum_ordProj_two_two_mul_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordProj[2] (2 * f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        2 * ordProj[2] (f L) :=
  Finset.sum_congr rfl fun L hL => ordProj_two_two_mul (h L hL)

/-- Generic: cardinality is at most the 2-part
sum over a phase. -/
theorem card_le_sum_ordProj_two_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordProj[2] (f L) := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L _ => by
    show 1 ≤ 2 ^ ((f L).factorization 2)
    exact pow_pos (a := (2 : ℕ)) (by norm_num) _

/-- Generic: 2-part sum over a phase is at most
cardinality times a bound. -/
theorem sum_ordProj_two_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      ordProj[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordProj[2] (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          ordProj[2] (f L))
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum fun L hL => h L hL
    _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: 2-part scales under powers
over a phase. -/
theorem sum_ordProj_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordProj[2] ((f L) ^ c)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (ordProj[2] (f L)) ^ c :=
  Finset.sum_congr rfl fun L _ => ordProj_two_pow (f L) c

/-- Generic: 2-part is multiplicative on products of
nonzero weights over a phase. -/
theorem sum_ordProj_two_mul_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0)
    (hg : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      g L ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordProj[2] ((f L) * (g L))) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordProj[2] (f L) * ordProj[2] (g L) :=
  Finset.sum_congr rfl fun L hL =>
    Nat.ordProj_mul 2 (hf L hL) (hg L hL)

/-- Generic: a constant power of two recovers
cardinality times that power under 2-part over a phase. -/
theorem sum_ordProj_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordProj[2] (2 ^ c)) =
      (Finset.filter p (Finset.Ioc J K)).card * 2 ^ c := by
  rw [ordProj_two_pow_eq]
  rw [Finset.sum_const, smul_eq_mul]

/-- Generic: 2-part times odd part recovers
weights over a phase. -/
theorem sum_ordProj_two_mul_ordCompl_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ordProj[2] (f L) * ordCompl[2] (f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_congr rfl fun L _ =>
    Nat.ordProj_mul_ordCompl_eq_self (f L) 2


/-- sum_ordProj_two_le_arm1_Ioc. -/
theorem sum_ordProj_two_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_le_filter_Ioc h

/-- sum_ordProj_two_odd_arm1_Ioc. -/
theorem sum_ordProj_two_odd_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordProj_two_odd_filter_Ioc h

/-- sum_ordProj_two_two_mul_arm1_Ioc. -/
theorem sum_ordProj_two_two_mul_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 * ordProj[2] (f L) :=
  sum_ordProj_two_two_mul_filter_Ioc h

/-- card_le_sum_ordProj_two_arm1_Ioc. -/
theorem card_le_sum_ordProj_two_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) :=
  card_le_sum_ordProj_two_filter_Ioc

/-- sum_ordProj_two_le_card_mul_arm1_Ioc. -/
theorem sum_ordProj_two_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordProj_two_le_card_mul_filter_Ioc h

/-- sum_ordProj_two_pow_arm1_Ioc. -/
theorem sum_ordProj_two_pow_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (ordProj[2] (f L)) ^ c :=
  sum_ordProj_two_pow_filter_Ioc

/-- sum_ordProj_two_mul_arm1_Ioc. -/
theorem sum_ordProj_two_mul_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordProj[2] (g L) :=
  sum_ordProj_two_mul_filter_Ioc hf hg

/-- sum_ordProj_two_pow_const_arm1_Ioc. -/
theorem sum_ordProj_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 ^ c)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * 2 ^ c :=
  sum_ordProj_two_pow_const_filter_Ioc

/-- sum_ordProj_two_mul_ordCompl_arm1_Ioc. -/
theorem sum_ordProj_two_mul_ordCompl_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_mul_ordCompl_filter_Ioc

/-- sum_ordProj_two_le_arm2_Ioc. -/
theorem sum_ordProj_two_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_le_filter_Ioc h

/-- sum_ordProj_two_odd_arm2_Ioc. -/
theorem sum_ordProj_two_odd_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordProj_two_odd_filter_Ioc h

/-- sum_ordProj_two_two_mul_arm2_Ioc. -/
theorem sum_ordProj_two_two_mul_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 * ordProj[2] (f L) :=
  sum_ordProj_two_two_mul_filter_Ioc h

/-- card_le_sum_ordProj_two_arm2_Ioc. -/
theorem card_le_sum_ordProj_two_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) :=
  card_le_sum_ordProj_two_filter_Ioc

/-- sum_ordProj_two_le_card_mul_arm2_Ioc. -/
theorem sum_ordProj_two_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordProj_two_le_card_mul_filter_Ioc h

/-- sum_ordProj_two_pow_arm2_Ioc. -/
theorem sum_ordProj_two_pow_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (ordProj[2] (f L)) ^ c :=
  sum_ordProj_two_pow_filter_Ioc

/-- sum_ordProj_two_mul_arm2_Ioc. -/
theorem sum_ordProj_two_mul_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordProj[2] (g L) :=
  sum_ordProj_two_mul_filter_Ioc hf hg

/-- sum_ordProj_two_pow_const_arm2_Ioc. -/
theorem sum_ordProj_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 ^ c)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * 2 ^ c :=
  sum_ordProj_two_pow_const_filter_Ioc

/-- sum_ordProj_two_mul_ordCompl_arm2_Ioc. -/
theorem sum_ordProj_two_mul_ordCompl_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_mul_ordCompl_filter_Ioc

/-- sum_ordProj_two_le_either_Ioc. -/
theorem sum_ordProj_two_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_le_filter_Ioc h

/-- sum_ordProj_two_odd_either_Ioc. -/
theorem sum_ordProj_two_odd_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordProj_two_odd_filter_Ioc h

/-- sum_ordProj_two_two_mul_either_Ioc. -/
theorem sum_ordProj_two_two_mul_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 * ordProj[2] (f L) :=
  sum_ordProj_two_two_mul_filter_Ioc h

/-- card_le_sum_ordProj_two_either_Ioc. -/
theorem card_le_sum_ordProj_two_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) :=
  card_le_sum_ordProj_two_filter_Ioc

/-- sum_ordProj_two_le_card_mul_either_Ioc. -/
theorem sum_ordProj_two_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordProj_two_le_card_mul_filter_Ioc h

/-- sum_ordProj_two_pow_either_Ioc. -/
theorem sum_ordProj_two_pow_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (ordProj[2] (f L)) ^ c :=
  sum_ordProj_two_pow_filter_Ioc

/-- sum_ordProj_two_mul_either_Ioc. -/
theorem sum_ordProj_two_mul_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordProj[2] (g L) :=
  sum_ordProj_two_mul_filter_Ioc hf hg

/-- sum_ordProj_two_pow_const_either_Ioc. -/
theorem sum_ordProj_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 ^ c)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * 2 ^ c :=
  sum_ordProj_two_pow_const_filter_Ioc

/-- sum_ordProj_two_mul_ordCompl_either_Ioc. -/
theorem sum_ordProj_two_mul_ordCompl_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_mul_ordCompl_filter_Ioc

/-- sum_ordProj_two_le_both_Ioc. -/
theorem sum_ordProj_two_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_le_filter_Ioc h

/-- sum_ordProj_two_odd_both_Ioc. -/
theorem sum_ordProj_two_odd_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordProj_two_odd_filter_Ioc h

/-- sum_ordProj_two_two_mul_both_Ioc. -/
theorem sum_ordProj_two_two_mul_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 * ordProj[2] (f L) :=
  sum_ordProj_two_two_mul_filter_Ioc h

/-- card_le_sum_ordProj_two_both_Ioc. -/
theorem card_le_sum_ordProj_two_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) :=
  card_le_sum_ordProj_two_filter_Ioc

/-- sum_ordProj_two_le_card_mul_both_Ioc. -/
theorem sum_ordProj_two_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordProj_two_le_card_mul_filter_Ioc h

/-- sum_ordProj_two_pow_both_Ioc. -/
theorem sum_ordProj_two_pow_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (ordProj[2] (f L)) ^ c :=
  sum_ordProj_two_pow_filter_Ioc

/-- sum_ordProj_two_mul_both_Ioc. -/
theorem sum_ordProj_two_mul_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordProj[2] (g L) :=
  sum_ordProj_two_mul_filter_Ioc hf hg

/-- sum_ordProj_two_pow_const_both_Ioc. -/
theorem sum_ordProj_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 ^ c)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * 2 ^ c :=
  sum_ordProj_two_pow_const_filter_Ioc

/-- sum_ordProj_two_mul_ordCompl_both_Ioc. -/
theorem sum_ordProj_two_mul_ordCompl_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_mul_ordCompl_filter_Ioc

/-- sum_ordProj_two_le_neither_Ioc. -/
theorem sum_ordProj_two_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_le_filter_Ioc h

/-- sum_ordProj_two_odd_neither_Ioc. -/
theorem sum_ordProj_two_odd_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordProj_two_odd_filter_Ioc h

/-- sum_ordProj_two_two_mul_neither_Ioc. -/
theorem sum_ordProj_two_two_mul_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 * ordProj[2] (f L) :=
  sum_ordProj_two_two_mul_filter_Ioc h

/-- card_le_sum_ordProj_two_neither_Ioc. -/
theorem card_le_sum_ordProj_two_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) :=
  card_le_sum_ordProj_two_filter_Ioc

/-- sum_ordProj_two_le_card_mul_neither_Ioc. -/
theorem sum_ordProj_two_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordProj_two_le_card_mul_filter_Ioc h

/-- sum_ordProj_two_pow_neither_Ioc. -/
theorem sum_ordProj_two_pow_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (ordProj[2] (f L)) ^ c :=
  sum_ordProj_two_pow_filter_Ioc

/-- sum_ordProj_two_mul_neither_Ioc. -/
theorem sum_ordProj_two_mul_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordProj[2] (g L) :=
  sum_ordProj_two_mul_filter_Ioc hf hg

/-- sum_ordProj_two_pow_const_neither_Ioc. -/
theorem sum_ordProj_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 ^ c)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * 2 ^ c :=
  sum_ordProj_two_pow_const_filter_Ioc

/-- sum_ordProj_two_mul_ordCompl_neither_Ioc. -/
theorem sum_ordProj_two_mul_ordCompl_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_mul_ordCompl_filter_Ioc

/-- sum_ordProj_two_le_exactlyOne_Ioc. -/
theorem sum_ordProj_two_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_le_filter_Ioc h

/-- sum_ordProj_two_odd_exactlyOne_Ioc. -/
theorem sum_ordProj_two_odd_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordProj_two_odd_filter_Ioc h

/-- sum_ordProj_two_two_mul_exactlyOne_Ioc. -/
theorem sum_ordProj_two_two_mul_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 * ordProj[2] (f L) :=
  sum_ordProj_two_two_mul_filter_Ioc h

/-- card_le_sum_ordProj_two_exactlyOne_Ioc. -/
theorem card_le_sum_ordProj_two_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) :=
  card_le_sum_ordProj_two_filter_Ioc

/-- sum_ordProj_two_le_card_mul_exactlyOne_Ioc. -/
theorem sum_ordProj_two_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordProj_two_le_card_mul_filter_Ioc h

/-- sum_ordProj_two_pow_exactlyOne_Ioc. -/
theorem sum_ordProj_two_pow_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (ordProj[2] (f L)) ^ c :=
  sum_ordProj_two_pow_filter_Ioc

/-- sum_ordProj_two_mul_exactlyOne_Ioc. -/
theorem sum_ordProj_two_mul_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordProj[2] (g L) :=
  sum_ordProj_two_mul_filter_Ioc hf hg

/-- sum_ordProj_two_pow_const_exactlyOne_Ioc. -/
theorem sum_ordProj_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 ^ c)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * 2 ^ c :=
  sum_ordProj_two_pow_const_filter_Ioc

/-- sum_ordProj_two_mul_ordCompl_exactlyOne_Ioc. -/
theorem sum_ordProj_two_mul_ordCompl_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_mul_ordCompl_filter_Ioc

/-- sum_ordProj_two_le_arm1Only_Ioc. -/
theorem sum_ordProj_two_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_le_filter_Ioc h

/-- sum_ordProj_two_odd_arm1Only_Ioc. -/
theorem sum_ordProj_two_odd_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordProj_two_odd_filter_Ioc h

/-- sum_ordProj_two_two_mul_arm1Only_Ioc. -/
theorem sum_ordProj_two_two_mul_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 * ordProj[2] (f L) :=
  sum_ordProj_two_two_mul_filter_Ioc h

/-- card_le_sum_ordProj_two_arm1Only_Ioc. -/
theorem card_le_sum_ordProj_two_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) :=
  card_le_sum_ordProj_two_filter_Ioc

/-- sum_ordProj_two_le_card_mul_arm1Only_Ioc. -/
theorem sum_ordProj_two_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordProj_two_le_card_mul_filter_Ioc h

/-- sum_ordProj_two_pow_arm1Only_Ioc. -/
theorem sum_ordProj_two_pow_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (ordProj[2] (f L)) ^ c :=
  sum_ordProj_two_pow_filter_Ioc

/-- sum_ordProj_two_mul_arm1Only_Ioc. -/
theorem sum_ordProj_two_mul_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordProj[2] (g L) :=
  sum_ordProj_two_mul_filter_Ioc hf hg

/-- sum_ordProj_two_pow_const_arm1Only_Ioc. -/
theorem sum_ordProj_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 ^ c)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * 2 ^ c :=
  sum_ordProj_two_pow_const_filter_Ioc

/-- sum_ordProj_two_mul_ordCompl_arm1Only_Ioc. -/
theorem sum_ordProj_two_mul_ordCompl_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_mul_ordCompl_filter_Ioc

/-- sum_ordProj_two_le_arm2Only_Ioc. -/
theorem sum_ordProj_two_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_le_filter_Ioc h

/-- sum_ordProj_two_odd_arm2Only_Ioc. -/
theorem sum_ordProj_two_odd_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ¬ 2 ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_ordProj_two_odd_filter_Ioc h

/-- sum_ordProj_two_two_mul_arm2Only_Ioc. -/
theorem sum_ordProj_two_two_mul_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 * f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 * ordProj[2] (f L) :=
  sum_ordProj_two_two_mul_filter_Ioc h

/-- card_le_sum_ordProj_two_arm2Only_Ioc. -/
theorem card_le_sum_ordProj_two_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) :=
  card_le_sum_ordProj_two_filter_Ioc

/-- sum_ordProj_two_le_card_mul_arm2Only_Ioc. -/
theorem sum_ordProj_two_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_ordProj_two_le_card_mul_filter_Ioc h

/-- sum_ordProj_two_pow_arm2Only_Ioc. -/
theorem sum_ordProj_two_pow_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (ordProj[2] (f L)) ^ c :=
  sum_ordProj_two_pow_filter_Ioc

/-- sum_ordProj_two_mul_arm2Only_Ioc. -/
theorem sum_ordProj_two_mul_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordProj[2] (g L) :=
  sum_ordProj_two_mul_filter_Ioc hf hg

/-- sum_ordProj_two_pow_const_arm2Only_Ioc. -/
theorem sum_ordProj_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (2 ^ c)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * 2 ^ c :=
  sum_ordProj_two_pow_const_filter_Ioc

/-- sum_ordProj_two_mul_ordCompl_arm2Only_Ioc. -/
theorem sum_ordProj_two_mul_ordCompl_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ordProj[2] (f L) * ordCompl[2] (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_ordProj_two_mul_ordCompl_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_ordProj_two_le_filter_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_odd_filter_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_two_mul_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_ordProj_two_filter_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_filter_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_ordCompl_filter_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_arm1_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_odd_arm1_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_two_mul_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_ordProj_two_arm1_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_ordCompl_arm1_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_arm2_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_odd_arm2_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_two_mul_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_ordProj_two_arm2_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_ordCompl_arm2_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_either_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_odd_either_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_two_mul_either_Ioc

#print axioms B17SlopeTests.card_le_sum_ordProj_two_either_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_either_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_ordCompl_either_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_both_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_odd_both_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_two_mul_both_Ioc

#print axioms B17SlopeTests.card_le_sum_ordProj_two_both_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_both_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_ordCompl_both_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_neither_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_odd_neither_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_two_mul_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_ordProj_two_neither_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_neither_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_ordCompl_neither_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_odd_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_two_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_ordProj_two_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_ordCompl_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_odd_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_two_mul_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_ordProj_two_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_ordCompl_arm1Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_odd_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_two_mul_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_ordProj_two_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_ordProj_two_mul_ordCompl_arm2Only_Ioc
