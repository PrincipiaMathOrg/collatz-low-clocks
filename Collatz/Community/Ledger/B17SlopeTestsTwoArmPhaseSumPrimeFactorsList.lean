import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumPrimeFactors

/-!
# B17 slope tests: prime-factor-list length sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius, square-root, base-two logarithm,
bit-length and distinct-prime-factor algebra of arbitrary
nonnegative weights over each arm phase in a horizon window.
Here are the prime-factor-list length
(`Nat.primeFactorsList.length`, prime factors counted with
multiplicity) identities: domination by the weight sum, exact
recovery on prime weights, powers of two recover the weight
sum, positivity above one, the cardinality-times-bound
estimate, scaling under powers, additivity on products,
constant prime powers, and domination of the
distinct-prime-factor count.  Weights `f` are arbitrary;
this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem two_pow_length_le_prod (l : List ℕ)
    (h : ∀ p ∈ l, 2 ≤ p) : 2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : 2 ≤ a := h a (by simp)
      have ih' := ih (fun p hp => h p (List.mem_cons_of_mem a hp))
      simp only [List.length_cons, List.prod_cons, pow_succ]
      calc 2 ^ l.length * 2 ≤ l.prod * a :=
            Nat.mul_le_mul ih' ha
        _ = a * l.prod := Nat.mul_comm _ _

private theorem length_primeFactorsList_le_self (n : ℕ) :
    n.primeFactorsList.length ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hprod : n.primeFactorsList.prod = n :=
      Nat.prod_primeFactorsList (by omega)
    have h2 : 2 ^ n.primeFactorsList.length ≤ n := by
      have hle := two_pow_length_le_prod n.primeFactorsList
        (fun p hp =>
          ((Nat.mem_primeFactorsList (by omega)).mp hp).1.two_le)
      rwa [hprod] at hle
    exact le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2

private theorem length_primeFactorsList_eq_factorization_sum
    (n : ℕ) :
    n.primeFactorsList.length =
      n.factorization.sum (fun _ k => k) := by
  rw [Nat.factorization]
  show n.primeFactorsList.length =
    (Multiset.toFinsupp _).sum (fun x => id)
  rw [Multiset.toFinsupp_sum_eq]
  simp

private theorem length_primeFactorsList_pow (n c : ℕ) :
    (n ^ c).primeFactorsList.length =
      c * n.primeFactorsList.length := by
  rw [length_primeFactorsList_eq_factorization_sum,
    length_primeFactorsList_eq_factorization_sum,
    Nat.factorization_pow]
  rw [Finsupp.sum_smul_index (fun _ => rfl)]
  unfold Finsupp.sum
  rw [Finset.mul_sum]

private theorem length_primeFactorsList_mul {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length =
      a.primeFactorsList.length +
        b.primeFactorsList.length := by
  rw [length_primeFactorsList_eq_factorization_sum,
    length_primeFactorsList_eq_factorization_sum,
    length_primeFactorsList_eq_factorization_sum,
    Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- Generic: prime-factor-list length sum over a phase is
at most the weight sum. -/
theorem sum_length_primeFactorsList_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactorsList.length) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L _ =>
    length_primeFactorsList_le_self (f L)

/-- Generic: prime weights recover the cardinality under
prime-factor-list length over a phase. -/
theorem sum_length_primeFactorsList_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactorsList.length) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro L hL
  rw [Nat.primeFactorsList_prime (h L hL)]
  rfl

/-- Generic: powers of two recover the weight sum under
prime-factor-list length over a phase. -/
theorem sum_length_primeFactorsList_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (2 ^ (f L)).primeFactorsList.length) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  apply Finset.sum_congr rfl
  intro L _
  rw [length_primeFactorsList_pow, Nat.primeFactorsList_prime Nat.prime_two]
  simp

/-- Generic: weights above one have prime-factor-list
length sum at least the cardinality over a phase. -/
theorem card_le_sum_length_primeFactorsList_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      2 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactorsList.length := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro L hL
  have h2 := h L hL
  obtain ⟨q, hq, hdvd⟩ :=
    Nat.exists_prime_and_dvd (show f L ≠ 1 by omega)
  have hmem : q ∈ (f L).primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hdvd⟩
  exact List.length_pos_of_mem hmem

/-- Generic: prime-factor-list length sum over a phase is
at most cardinality times a bound. -/
theorem sum_length_primeFactorsList_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactorsList.length) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (f L).primeFactorsList.length)
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum fun L hL =>
          le_trans (length_primeFactorsList_le_self (f L))
            (h L hL)
    _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: prime-factor-list length scales under powers
over a phase. -/
theorem sum_length_primeFactorsList_pow_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ((f L) ^ c).primeFactorsList.length) =
      c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactorsList.length := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  exact length_primeFactorsList_pow (f L) c

/-- Generic: prime-factor-list length is additive on
products over a phase. -/
theorem sum_length_primeFactorsList_mul_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ((f L) * (g L)).primeFactorsList.length) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (f L).primeFactorsList.length) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (g L).primeFactorsList.length := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L hL
  obtain ⟨hf, hg⟩ := h L hL
  exact length_primeFactorsList_mul hf hg

/-- Generic: a constant prime power recovers cardinality
times the exponent under prime-factor-list length over a
phase. -/
theorem sum_length_primeFactorsList_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ}
    (hq : Nat.Prime q) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (q ^ c).primeFactorsList.length) =
      (Finset.filter p (Finset.Ioc J K)).card * c := by
  rw [length_primeFactorsList_pow, Nat.primeFactorsList_prime hq]
  simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Generic: distinct-prime-factor count is at most
prime-factor-list length over a phase. -/
theorem sum_card_primeFactors_le_length_primeFactorsList_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactors.card) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactorsList.length := by
  apply Finset.sum_le_sum
  intro L _
  exact List.toFinset_card_le _


/-- sum_length_primeFactorsList_le_arm1_Ioc. -/
theorem sum_length_primeFactorsList_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_le_filter_Ioc

/-- sum_length_primeFactorsList_prime_arm1_Ioc. -/
theorem sum_length_primeFactorsList_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_length_primeFactorsList_prime_filter_Ioc h

/-- sum_length_primeFactorsList_two_pow_arm1_Ioc. -/
theorem sum_length_primeFactorsList_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactorsList.length) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_two_pow_filter_Ioc

/-- card_le_sum_length_primeFactorsList_arm1_Ioc. -/
theorem card_le_sum_length_primeFactorsList_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  card_le_sum_length_primeFactorsList_filter_Ioc h

/-- sum_length_primeFactorsList_le_card_mul_arm1_Ioc. -/
theorem sum_length_primeFactorsList_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_length_primeFactorsList_le_card_mul_filter_Ioc h

/-- sum_length_primeFactorsList_pow_arm1_Ioc. -/
theorem sum_length_primeFactorsList_pow_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactorsList.length) = c * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_length_primeFactorsList_pow_filter_Ioc

/-- sum_length_primeFactorsList_mul_arm1_Ioc. -/
theorem sum_length_primeFactorsList_mul_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactorsList.length) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (g L).primeFactorsList.length :=
  sum_length_primeFactorsList_mul_filter_Ioc h

/-- sum_length_primeFactorsList_prime_pow_const_arm1_Ioc. -/
theorem sum_length_primeFactorsList_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactorsList.length) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_length_primeFactorsList_prime_pow_const_filter_Ioc hq

/-- sum_card_primeFactors_le_length_primeFactorsList_arm1_Ioc. -/
theorem sum_card_primeFactors_le_length_primeFactorsList_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_card_primeFactors_le_length_primeFactorsList_filter_Ioc

/-- sum_length_primeFactorsList_le_arm2_Ioc. -/
theorem sum_length_primeFactorsList_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_le_filter_Ioc

/-- sum_length_primeFactorsList_prime_arm2_Ioc. -/
theorem sum_length_primeFactorsList_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_length_primeFactorsList_prime_filter_Ioc h

/-- sum_length_primeFactorsList_two_pow_arm2_Ioc. -/
theorem sum_length_primeFactorsList_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactorsList.length) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_two_pow_filter_Ioc

/-- card_le_sum_length_primeFactorsList_arm2_Ioc. -/
theorem card_le_sum_length_primeFactorsList_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  card_le_sum_length_primeFactorsList_filter_Ioc h

/-- sum_length_primeFactorsList_le_card_mul_arm2_Ioc. -/
theorem sum_length_primeFactorsList_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_length_primeFactorsList_le_card_mul_filter_Ioc h

/-- sum_length_primeFactorsList_pow_arm2_Ioc. -/
theorem sum_length_primeFactorsList_pow_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactorsList.length) = c * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_length_primeFactorsList_pow_filter_Ioc

/-- sum_length_primeFactorsList_mul_arm2_Ioc. -/
theorem sum_length_primeFactorsList_mul_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactorsList.length) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (g L).primeFactorsList.length :=
  sum_length_primeFactorsList_mul_filter_Ioc h

/-- sum_length_primeFactorsList_prime_pow_const_arm2_Ioc. -/
theorem sum_length_primeFactorsList_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactorsList.length) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_length_primeFactorsList_prime_pow_const_filter_Ioc hq

/-- sum_card_primeFactors_le_length_primeFactorsList_arm2_Ioc. -/
theorem sum_card_primeFactors_le_length_primeFactorsList_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_card_primeFactors_le_length_primeFactorsList_filter_Ioc

/-- sum_length_primeFactorsList_le_either_Ioc. -/
theorem sum_length_primeFactorsList_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_le_filter_Ioc

/-- sum_length_primeFactorsList_prime_either_Ioc. -/
theorem sum_length_primeFactorsList_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_length_primeFactorsList_prime_filter_Ioc h

/-- sum_length_primeFactorsList_two_pow_either_Ioc. -/
theorem sum_length_primeFactorsList_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactorsList.length) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_two_pow_filter_Ioc

/-- card_le_sum_length_primeFactorsList_either_Ioc. -/
theorem card_le_sum_length_primeFactorsList_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  card_le_sum_length_primeFactorsList_filter_Ioc h

/-- sum_length_primeFactorsList_le_card_mul_either_Ioc. -/
theorem sum_length_primeFactorsList_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_length_primeFactorsList_le_card_mul_filter_Ioc h

/-- sum_length_primeFactorsList_pow_either_Ioc. -/
theorem sum_length_primeFactorsList_pow_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactorsList.length) = c * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_length_primeFactorsList_pow_filter_Ioc

/-- sum_length_primeFactorsList_mul_either_Ioc. -/
theorem sum_length_primeFactorsList_mul_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactorsList.length) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (g L).primeFactorsList.length :=
  sum_length_primeFactorsList_mul_filter_Ioc h

/-- sum_length_primeFactorsList_prime_pow_const_either_Ioc. -/
theorem sum_length_primeFactorsList_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactorsList.length) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_length_primeFactorsList_prime_pow_const_filter_Ioc hq

/-- sum_card_primeFactors_le_length_primeFactorsList_either_Ioc. -/
theorem sum_card_primeFactors_le_length_primeFactorsList_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_card_primeFactors_le_length_primeFactorsList_filter_Ioc

/-- sum_length_primeFactorsList_le_both_Ioc. -/
theorem sum_length_primeFactorsList_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_le_filter_Ioc

/-- sum_length_primeFactorsList_prime_both_Ioc. -/
theorem sum_length_primeFactorsList_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_length_primeFactorsList_prime_filter_Ioc h

/-- sum_length_primeFactorsList_two_pow_both_Ioc. -/
theorem sum_length_primeFactorsList_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactorsList.length) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_two_pow_filter_Ioc

/-- card_le_sum_length_primeFactorsList_both_Ioc. -/
theorem card_le_sum_length_primeFactorsList_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  card_le_sum_length_primeFactorsList_filter_Ioc h

/-- sum_length_primeFactorsList_le_card_mul_both_Ioc. -/
theorem sum_length_primeFactorsList_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_length_primeFactorsList_le_card_mul_filter_Ioc h

/-- sum_length_primeFactorsList_pow_both_Ioc. -/
theorem sum_length_primeFactorsList_pow_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactorsList.length) = c * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_length_primeFactorsList_pow_filter_Ioc

/-- sum_length_primeFactorsList_mul_both_Ioc. -/
theorem sum_length_primeFactorsList_mul_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactorsList.length) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (g L).primeFactorsList.length :=
  sum_length_primeFactorsList_mul_filter_Ioc h

/-- sum_length_primeFactorsList_prime_pow_const_both_Ioc. -/
theorem sum_length_primeFactorsList_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactorsList.length) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_length_primeFactorsList_prime_pow_const_filter_Ioc hq

/-- sum_card_primeFactors_le_length_primeFactorsList_both_Ioc. -/
theorem sum_card_primeFactors_le_length_primeFactorsList_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_card_primeFactors_le_length_primeFactorsList_filter_Ioc

/-- sum_length_primeFactorsList_le_neither_Ioc. -/
theorem sum_length_primeFactorsList_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_le_filter_Ioc

/-- sum_length_primeFactorsList_prime_neither_Ioc. -/
theorem sum_length_primeFactorsList_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_length_primeFactorsList_prime_filter_Ioc h

/-- sum_length_primeFactorsList_two_pow_neither_Ioc. -/
theorem sum_length_primeFactorsList_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactorsList.length) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_two_pow_filter_Ioc

/-- card_le_sum_length_primeFactorsList_neither_Ioc. -/
theorem card_le_sum_length_primeFactorsList_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  card_le_sum_length_primeFactorsList_filter_Ioc h

/-- sum_length_primeFactorsList_le_card_mul_neither_Ioc. -/
theorem sum_length_primeFactorsList_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_length_primeFactorsList_le_card_mul_filter_Ioc h

/-- sum_length_primeFactorsList_pow_neither_Ioc. -/
theorem sum_length_primeFactorsList_pow_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactorsList.length) = c * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_length_primeFactorsList_pow_filter_Ioc

/-- sum_length_primeFactorsList_mul_neither_Ioc. -/
theorem sum_length_primeFactorsList_mul_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactorsList.length) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (g L).primeFactorsList.length :=
  sum_length_primeFactorsList_mul_filter_Ioc h

/-- sum_length_primeFactorsList_prime_pow_const_neither_Ioc. -/
theorem sum_length_primeFactorsList_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactorsList.length) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_length_primeFactorsList_prime_pow_const_filter_Ioc hq

/-- sum_card_primeFactors_le_length_primeFactorsList_neither_Ioc. -/
theorem sum_card_primeFactors_le_length_primeFactorsList_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_card_primeFactors_le_length_primeFactorsList_filter_Ioc

/-- sum_length_primeFactorsList_le_exactlyOne_Ioc. -/
theorem sum_length_primeFactorsList_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_le_filter_Ioc

/-- sum_length_primeFactorsList_prime_exactlyOne_Ioc. -/
theorem sum_length_primeFactorsList_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_length_primeFactorsList_prime_filter_Ioc h

/-- sum_length_primeFactorsList_two_pow_exactlyOne_Ioc. -/
theorem sum_length_primeFactorsList_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactorsList.length) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_two_pow_filter_Ioc

/-- card_le_sum_length_primeFactorsList_exactlyOne_Ioc. -/
theorem card_le_sum_length_primeFactorsList_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  card_le_sum_length_primeFactorsList_filter_Ioc h

/-- sum_length_primeFactorsList_le_card_mul_exactlyOne_Ioc. -/
theorem sum_length_primeFactorsList_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_length_primeFactorsList_le_card_mul_filter_Ioc h

/-- sum_length_primeFactorsList_pow_exactlyOne_Ioc. -/
theorem sum_length_primeFactorsList_pow_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactorsList.length) = c * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_length_primeFactorsList_pow_filter_Ioc

/-- sum_length_primeFactorsList_mul_exactlyOne_Ioc. -/
theorem sum_length_primeFactorsList_mul_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactorsList.length) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (g L).primeFactorsList.length :=
  sum_length_primeFactorsList_mul_filter_Ioc h

/-- sum_length_primeFactorsList_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_length_primeFactorsList_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactorsList.length) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_length_primeFactorsList_prime_pow_const_filter_Ioc hq

/-- sum_card_primeFactors_le_length_primeFactorsList_exactlyOne_Ioc. -/
theorem sum_card_primeFactors_le_length_primeFactorsList_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_card_primeFactors_le_length_primeFactorsList_filter_Ioc

/-- sum_length_primeFactorsList_le_arm1Only_Ioc. -/
theorem sum_length_primeFactorsList_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_le_filter_Ioc

/-- sum_length_primeFactorsList_prime_arm1Only_Ioc. -/
theorem sum_length_primeFactorsList_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_length_primeFactorsList_prime_filter_Ioc h

/-- sum_length_primeFactorsList_two_pow_arm1Only_Ioc. -/
theorem sum_length_primeFactorsList_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactorsList.length) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_two_pow_filter_Ioc

/-- card_le_sum_length_primeFactorsList_arm1Only_Ioc. -/
theorem card_le_sum_length_primeFactorsList_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  card_le_sum_length_primeFactorsList_filter_Ioc h

/-- sum_length_primeFactorsList_le_card_mul_arm1Only_Ioc. -/
theorem sum_length_primeFactorsList_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_length_primeFactorsList_le_card_mul_filter_Ioc h

/-- sum_length_primeFactorsList_pow_arm1Only_Ioc. -/
theorem sum_length_primeFactorsList_pow_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactorsList.length) = c * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_length_primeFactorsList_pow_filter_Ioc

/-- sum_length_primeFactorsList_mul_arm1Only_Ioc. -/
theorem sum_length_primeFactorsList_mul_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactorsList.length) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (g L).primeFactorsList.length :=
  sum_length_primeFactorsList_mul_filter_Ioc h

/-- sum_length_primeFactorsList_prime_pow_const_arm1Only_Ioc. -/
theorem sum_length_primeFactorsList_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactorsList.length) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_length_primeFactorsList_prime_pow_const_filter_Ioc hq

/-- sum_card_primeFactors_le_length_primeFactorsList_arm1Only_Ioc. -/
theorem sum_card_primeFactors_le_length_primeFactorsList_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_card_primeFactors_le_length_primeFactorsList_filter_Ioc

/-- sum_length_primeFactorsList_le_arm2Only_Ioc. -/
theorem sum_length_primeFactorsList_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_le_filter_Ioc

/-- sum_length_primeFactorsList_prime_arm2Only_Ioc. -/
theorem sum_length_primeFactorsList_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_length_primeFactorsList_prime_filter_Ioc h

/-- sum_length_primeFactorsList_two_pow_arm2Only_Ioc. -/
theorem sum_length_primeFactorsList_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactorsList.length) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_length_primeFactorsList_two_pow_filter_Ioc

/-- card_le_sum_length_primeFactorsList_arm2Only_Ioc. -/
theorem card_le_sum_length_primeFactorsList_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  card_le_sum_length_primeFactorsList_filter_Ioc h

/-- sum_length_primeFactorsList_le_card_mul_arm2Only_Ioc. -/
theorem sum_length_primeFactorsList_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_length_primeFactorsList_le_card_mul_filter_Ioc h

/-- sum_length_primeFactorsList_pow_arm2Only_Ioc. -/
theorem sum_length_primeFactorsList_pow_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactorsList.length) = c * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_length_primeFactorsList_pow_filter_Ioc

/-- sum_length_primeFactorsList_mul_arm2Only_Ioc. -/
theorem sum_length_primeFactorsList_mul_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactorsList.length) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (g L).primeFactorsList.length :=
  sum_length_primeFactorsList_mul_filter_Ioc h

/-- sum_length_primeFactorsList_prime_pow_const_arm2Only_Ioc. -/
theorem sum_length_primeFactorsList_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactorsList.length) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_length_primeFactorsList_prime_pow_const_filter_Ioc hq

/-- sum_card_primeFactors_le_length_primeFactorsList_arm2Only_Ioc. -/
theorem sum_card_primeFactors_le_length_primeFactorsList_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactorsList.length :=
  sum_card_primeFactors_le_length_primeFactorsList_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_filter_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_filter_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_two_pow_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_length_primeFactorsList_filter_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_pow_filter_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_mul_filter_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_length_primeFactorsList_filter_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_arm1_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_arm1_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_two_pow_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_length_primeFactorsList_arm1_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_length_primeFactorsList_arm1_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_arm2_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_arm2_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_two_pow_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_length_primeFactorsList_arm2_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_length_primeFactorsList_arm2_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_either_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_either_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_two_pow_either_Ioc

#print axioms B17SlopeTests.card_le_sum_length_primeFactorsList_either_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_pow_either_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_mul_either_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_length_primeFactorsList_either_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_both_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_both_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_two_pow_both_Ioc

#print axioms B17SlopeTests.card_le_sum_length_primeFactorsList_both_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_pow_both_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_mul_both_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_length_primeFactorsList_both_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_neither_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_neither_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_two_pow_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_length_primeFactorsList_neither_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_pow_neither_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_mul_neither_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_length_primeFactorsList_neither_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_length_primeFactorsList_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_length_primeFactorsList_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_arm1Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_length_primeFactorsList_arm1Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_length_primeFactorsList_arm1Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_arm2Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_length_primeFactorsList_arm2Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_length_primeFactorsList_prime_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_length_primeFactorsList_arm2Only_Ioc
