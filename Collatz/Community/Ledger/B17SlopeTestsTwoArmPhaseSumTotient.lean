import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumGcd

/-!
# B17 slope tests: totient sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus and gcd/lcm algebra of
arbitrary nonnegative weights over each arm phase in a horizon
window.  Here are the Euler totient identities: domination by
the weight sum and by cardinality times a bound, cardinality
recovered below the successor totient sum, multiplicativity
under coprimality, the prime case, positivity, evenness above
two, prime powers, and powers of two.  Weights `f` and the
modulus/bound are arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: a totient sum is at most the weight sum over
a phase. -/
theorem sum_totient_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.totient (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  apply Finset.sum_le_sum
  intro L _
  exact Nat.totient_le _

/-- Generic: cardinality is at most a successor totient
sum over a phase. -/
theorem card_le_sum_totient_succ_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.totient (f L + 1) := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro L _
  exact Nat.totient_pos.mpr (Nat.succ_pos _)

/-- Generic: a totient sum is at most cardinality times a
pointwise bound over a phase. -/
theorem sum_totient_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.totient (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro L hL
  exact le_trans (Nat.totient_le _) (h L hL)

/-- Generic: totient sums are multiplicative under
coprimality over a phase. -/
theorem sum_totient_mul_of_coprime_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.totient (f L * c)) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.totient (f L)) * Nat.totient c := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro L hL
  exact Nat.totient_mul (h L hL)

/-- Generic: for prime weights the totient sum plus the
cardinality is the weight sum over a phase. -/
theorem sum_totient_add_card_of_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.totient (f L)) +
        (Finset.filter p (Finset.Ioc J K)).card =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L hL
  rw [Nat.totient_prime (h L hL)]
  exact Nat.sub_add_cancel (Nat.le_trans (by norm_num) (h L hL).two_le)

/-- Generic: a totient sum of positive weights is positive
on a nonempty phase. -/
theorem sum_totient_pos_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (hne : (Finset.filter p (Finset.Ioc J K)).Nonempty)
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.totient (f L) :=
  Finset.sum_pos
    (fun L hL => Nat.totient_pos.mpr (h L hL)) hne

/-- Generic: a totient sum of weights above two is even
over a phase. -/
theorem even_sum_totient_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), 2 < f L) :
    Even (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.totient (f L)) :=
  Finset.even_sum _
    (fun L hL => Nat.totient_even (h L hL))

/-- Generic: a constant prime-power totient sum over a
phase. -/
theorem sum_totient_prime_pow_filter_Ioc
    {p : ℕ → Prop} {J K c k : ℕ} (hc : c.Prime)
    (hk : 0 < k) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.totient (c ^ k)) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c ^ (k - 1) * (c - 1)) := by
  rw [Finset.sum_const, Nat.totient_prime_pow hc hk,
    smul_eq_mul]

/-- Generic: totients of successor powers of two recover
the power sum over a phase. -/
theorem sum_totient_two_pow_succ_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.totient (2 ^ (f L + 1))) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), 2 ^ (f L) := by
  apply Finset.sum_congr rfl
  intro L _
  simpa using
    Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos (f L))


/-- sum_totient_le_arm1_Ioc. -/
theorem sum_totient_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_le_filter_Ioc

/-- card_le_sum_totient_succ_arm1_Ioc. -/
theorem card_le_sum_totient_succ_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L + 1) :=
  card_le_sum_totient_succ_filter_Ioc

/-- sum_totient_le_card_mul_arm1_Ioc. -/
theorem sum_totient_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_totient_le_card_mul_filter_Ioc h

/-- sum_totient_mul_of_coprime_arm1_Ioc. -/
theorem sum_totient_mul_of_coprime_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L * c)) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) * Nat.totient c :=
  sum_totient_mul_of_coprime_filter_Ioc h

/-- sum_totient_add_card_of_prime_arm1_Ioc. -/
theorem sum_totient_add_card_of_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) + (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_add_card_of_prime_filter_Ioc h

/-- sum_totient_pos_arm1_Ioc. -/
theorem sum_totient_pos_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L) :=
  sum_totient_pos_filter_Ioc hne h

/-- even_sum_totient_arm1_Ioc. -/
theorem even_sum_totient_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 < f L) :
    Even (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) :=
  even_sum_totient_filter_Ioc h

/-- sum_totient_prime_pow_arm1_Ioc. -/
theorem sum_totient_prime_pow_arm1_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 0 < k) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.totient (c ^ k)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c ^ (k - 1) * (c - 1)) :=
  sum_totient_prime_pow_filter_Ioc hc hk

/-- sum_totient_two_pow_succ_arm1_Ioc. -/
theorem sum_totient_two_pow_succ_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.totient (2 ^ (f L + 1))) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_totient_two_pow_succ_filter_Ioc

/-- sum_totient_le_arm2_Ioc. -/
theorem sum_totient_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_le_filter_Ioc

/-- card_le_sum_totient_succ_arm2_Ioc. -/
theorem card_le_sum_totient_succ_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L + 1) :=
  card_le_sum_totient_succ_filter_Ioc

/-- sum_totient_le_card_mul_arm2_Ioc. -/
theorem sum_totient_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_totient_le_card_mul_filter_Ioc h

/-- sum_totient_mul_of_coprime_arm2_Ioc. -/
theorem sum_totient_mul_of_coprime_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L * c)) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) * Nat.totient c :=
  sum_totient_mul_of_coprime_filter_Ioc h

/-- sum_totient_add_card_of_prime_arm2_Ioc. -/
theorem sum_totient_add_card_of_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) + (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_add_card_of_prime_filter_Ioc h

/-- sum_totient_pos_arm2_Ioc. -/
theorem sum_totient_pos_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L) :=
  sum_totient_pos_filter_Ioc hne h

/-- even_sum_totient_arm2_Ioc. -/
theorem even_sum_totient_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 < f L) :
    Even (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) :=
  even_sum_totient_filter_Ioc h

/-- sum_totient_prime_pow_arm2_Ioc. -/
theorem sum_totient_prime_pow_arm2_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 0 < k) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.totient (c ^ k)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c ^ (k - 1) * (c - 1)) :=
  sum_totient_prime_pow_filter_Ioc hc hk

/-- sum_totient_two_pow_succ_arm2_Ioc. -/
theorem sum_totient_two_pow_succ_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.totient (2 ^ (f L + 1))) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_totient_two_pow_succ_filter_Ioc

/-- sum_totient_le_either_Ioc. -/
theorem sum_totient_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_le_filter_Ioc

/-- card_le_sum_totient_succ_either_Ioc. -/
theorem card_le_sum_totient_succ_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L + 1) :=
  card_le_sum_totient_succ_filter_Ioc

/-- sum_totient_le_card_mul_either_Ioc. -/
theorem sum_totient_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_totient_le_card_mul_filter_Ioc h

/-- sum_totient_mul_of_coprime_either_Ioc. -/
theorem sum_totient_mul_of_coprime_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L * c)) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) * Nat.totient c :=
  sum_totient_mul_of_coprime_filter_Ioc h

/-- sum_totient_add_card_of_prime_either_Ioc. -/
theorem sum_totient_add_card_of_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) + (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_add_card_of_prime_filter_Ioc h

/-- sum_totient_pos_either_Ioc. -/
theorem sum_totient_pos_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L) :=
  sum_totient_pos_filter_Ioc hne h

/-- even_sum_totient_either_Ioc. -/
theorem even_sum_totient_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 < f L) :
    Even (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) :=
  even_sum_totient_filter_Ioc h

/-- sum_totient_prime_pow_either_Ioc. -/
theorem sum_totient_prime_pow_either_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 0 < k) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (c ^ k)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c ^ (k - 1) * (c - 1)) :=
  sum_totient_prime_pow_filter_Ioc hc hk

/-- sum_totient_two_pow_succ_either_Ioc. -/
theorem sum_totient_two_pow_succ_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (2 ^ (f L + 1))) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_totient_two_pow_succ_filter_Ioc

/-- sum_totient_le_both_Ioc. -/
theorem sum_totient_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_le_filter_Ioc

/-- card_le_sum_totient_succ_both_Ioc. -/
theorem card_le_sum_totient_succ_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L + 1) :=
  card_le_sum_totient_succ_filter_Ioc

/-- sum_totient_le_card_mul_both_Ioc. -/
theorem sum_totient_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_totient_le_card_mul_filter_Ioc h

/-- sum_totient_mul_of_coprime_both_Ioc. -/
theorem sum_totient_mul_of_coprime_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L * c)) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) * Nat.totient c :=
  sum_totient_mul_of_coprime_filter_Ioc h

/-- sum_totient_add_card_of_prime_both_Ioc. -/
theorem sum_totient_add_card_of_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) + (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_add_card_of_prime_filter_Ioc h

/-- sum_totient_pos_both_Ioc. -/
theorem sum_totient_pos_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L) :=
  sum_totient_pos_filter_Ioc hne h

/-- even_sum_totient_both_Ioc. -/
theorem even_sum_totient_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 < f L) :
    Even (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) :=
  even_sum_totient_filter_Ioc h

/-- sum_totient_prime_pow_both_Ioc. -/
theorem sum_totient_prime_pow_both_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 0 < k) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.totient (c ^ k)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c ^ (k - 1) * (c - 1)) :=
  sum_totient_prime_pow_filter_Ioc hc hk

/-- sum_totient_two_pow_succ_both_Ioc. -/
theorem sum_totient_two_pow_succ_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.totient (2 ^ (f L + 1))) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_totient_two_pow_succ_filter_Ioc

/-- sum_totient_le_neither_Ioc. -/
theorem sum_totient_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_le_filter_Ioc

/-- card_le_sum_totient_succ_neither_Ioc. -/
theorem card_le_sum_totient_succ_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L + 1) :=
  card_le_sum_totient_succ_filter_Ioc

/-- sum_totient_le_card_mul_neither_Ioc. -/
theorem sum_totient_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_totient_le_card_mul_filter_Ioc h

/-- sum_totient_mul_of_coprime_neither_Ioc. -/
theorem sum_totient_mul_of_coprime_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L * c)) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) * Nat.totient c :=
  sum_totient_mul_of_coprime_filter_Ioc h

/-- sum_totient_add_card_of_prime_neither_Ioc. -/
theorem sum_totient_add_card_of_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) + (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_add_card_of_prime_filter_Ioc h

/-- sum_totient_pos_neither_Ioc. -/
theorem sum_totient_pos_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L) :=
  sum_totient_pos_filter_Ioc hne h

/-- even_sum_totient_neither_Ioc. -/
theorem even_sum_totient_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 < f L) :
    Even (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) :=
  even_sum_totient_filter_Ioc h

/-- sum_totient_prime_pow_neither_Ioc. -/
theorem sum_totient_prime_pow_neither_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 0 < k) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (c ^ k)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c ^ (k - 1) * (c - 1)) :=
  sum_totient_prime_pow_filter_Ioc hc hk

/-- sum_totient_two_pow_succ_neither_Ioc. -/
theorem sum_totient_two_pow_succ_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.totient (2 ^ (f L + 1))) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_totient_two_pow_succ_filter_Ioc

/-- sum_totient_le_exactlyOne_Ioc. -/
theorem sum_totient_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_le_filter_Ioc

/-- card_le_sum_totient_succ_exactlyOne_Ioc. -/
theorem card_le_sum_totient_succ_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L + 1) :=
  card_le_sum_totient_succ_filter_Ioc

/-- sum_totient_le_card_mul_exactlyOne_Ioc. -/
theorem sum_totient_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_totient_le_card_mul_filter_Ioc h

/-- sum_totient_mul_of_coprime_exactlyOne_Ioc. -/
theorem sum_totient_mul_of_coprime_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L * c)) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) * Nat.totient c :=
  sum_totient_mul_of_coprime_filter_Ioc h

/-- sum_totient_add_card_of_prime_exactlyOne_Ioc. -/
theorem sum_totient_add_card_of_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) + (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_add_card_of_prime_filter_Ioc h

/-- sum_totient_pos_exactlyOne_Ioc. -/
theorem sum_totient_pos_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L) :=
  sum_totient_pos_filter_Ioc hne h

/-- even_sum_totient_exactlyOne_Ioc. -/
theorem even_sum_totient_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 < f L) :
    Even (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) :=
  even_sum_totient_filter_Ioc h

/-- sum_totient_prime_pow_exactlyOne_Ioc. -/
theorem sum_totient_prime_pow_exactlyOne_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 0 < k) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.totient (c ^ k)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c ^ (k - 1) * (c - 1)) :=
  sum_totient_prime_pow_filter_Ioc hc hk

/-- sum_totient_two_pow_succ_exactlyOne_Ioc. -/
theorem sum_totient_two_pow_succ_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.totient (2 ^ (f L + 1))) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_totient_two_pow_succ_filter_Ioc

/-- sum_totient_le_arm1Only_Ioc. -/
theorem sum_totient_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_le_filter_Ioc

/-- card_le_sum_totient_succ_arm1Only_Ioc. -/
theorem card_le_sum_totient_succ_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L + 1) :=
  card_le_sum_totient_succ_filter_Ioc

/-- sum_totient_le_card_mul_arm1Only_Ioc. -/
theorem sum_totient_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_totient_le_card_mul_filter_Ioc h

/-- sum_totient_mul_of_coprime_arm1Only_Ioc. -/
theorem sum_totient_mul_of_coprime_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L * c)) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) * Nat.totient c :=
  sum_totient_mul_of_coprime_filter_Ioc h

/-- sum_totient_add_card_of_prime_arm1Only_Ioc. -/
theorem sum_totient_add_card_of_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) + (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_add_card_of_prime_filter_Ioc h

/-- sum_totient_pos_arm1Only_Ioc. -/
theorem sum_totient_pos_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L) :=
  sum_totient_pos_filter_Ioc hne h

/-- even_sum_totient_arm1Only_Ioc. -/
theorem even_sum_totient_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 < f L) :
    Even (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) :=
  even_sum_totient_filter_Ioc h

/-- sum_totient_prime_pow_arm1Only_Ioc. -/
theorem sum_totient_prime_pow_arm1Only_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 0 < k) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (c ^ k)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c ^ (k - 1) * (c - 1)) :=
  sum_totient_prime_pow_filter_Ioc hc hk

/-- sum_totient_two_pow_succ_arm1Only_Ioc. -/
theorem sum_totient_two_pow_succ_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (2 ^ (f L + 1))) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_totient_two_pow_succ_filter_Ioc

/-- sum_totient_le_arm2Only_Ioc. -/
theorem sum_totient_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_le_filter_Ioc

/-- card_le_sum_totient_succ_arm2Only_Ioc. -/
theorem card_le_sum_totient_succ_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L + 1) :=
  card_le_sum_totient_succ_filter_Ioc

/-- sum_totient_le_card_mul_arm2Only_Ioc. -/
theorem sum_totient_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_totient_le_card_mul_filter_Ioc h

/-- sum_totient_mul_of_coprime_arm2Only_Ioc. -/
theorem sum_totient_mul_of_coprime_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L * c)) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) * Nat.totient c :=
  sum_totient_mul_of_coprime_filter_Ioc h

/-- sum_totient_add_card_of_prime_arm2Only_Ioc. -/
theorem sum_totient_add_card_of_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) + (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_totient_add_card_of_prime_filter_Ioc h

/-- sum_totient_pos_arm2Only_Ioc. -/
theorem sum_totient_pos_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L) :=
  sum_totient_pos_filter_Ioc hne h

/-- even_sum_totient_arm2Only_Ioc. -/
theorem even_sum_totient_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 < f L) :
    Even (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (f L)) :=
  even_sum_totient_filter_Ioc h

/-- sum_totient_prime_pow_arm2Only_Ioc. -/
theorem sum_totient_prime_pow_arm2Only_Ioc {r J K c k : ℕ} (hc : c.Prime) (hk : 0 < k) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (c ^ k)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c ^ (k - 1) * (c - 1)) :=
  sum_totient_prime_pow_filter_Ioc hc hk

/-- sum_totient_two_pow_succ_arm2Only_Ioc. -/
theorem sum_totient_two_pow_succ_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.totient (2 ^ (f L + 1))) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_totient_two_pow_succ_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_totient_le_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_totient_succ_filter_Ioc

#print axioms B17SlopeTests.sum_totient_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_totient_mul_of_coprime_filter_Ioc

#print axioms B17SlopeTests.sum_totient_add_card_of_prime_filter_Ioc

#print axioms B17SlopeTests.sum_totient_pos_filter_Ioc

#print axioms B17SlopeTests.even_sum_totient_filter_Ioc

#print axioms B17SlopeTests.sum_totient_prime_pow_filter_Ioc

#print axioms B17SlopeTests.sum_totient_two_pow_succ_filter_Ioc

#print axioms B17SlopeTests.sum_totient_le_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_totient_succ_arm1_Ioc

#print axioms B17SlopeTests.sum_totient_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_totient_mul_of_coprime_arm1_Ioc

#print axioms B17SlopeTests.sum_totient_add_card_of_prime_arm1_Ioc

#print axioms B17SlopeTests.sum_totient_pos_arm1_Ioc

#print axioms B17SlopeTests.even_sum_totient_arm1_Ioc

#print axioms B17SlopeTests.sum_totient_prime_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_totient_two_pow_succ_arm1_Ioc

#print axioms B17SlopeTests.sum_totient_le_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_totient_succ_arm2_Ioc

#print axioms B17SlopeTests.sum_totient_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_totient_mul_of_coprime_arm2_Ioc

#print axioms B17SlopeTests.sum_totient_add_card_of_prime_arm2_Ioc

#print axioms B17SlopeTests.sum_totient_pos_arm2_Ioc

#print axioms B17SlopeTests.even_sum_totient_arm2_Ioc

#print axioms B17SlopeTests.sum_totient_prime_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_totient_two_pow_succ_arm2_Ioc

#print axioms B17SlopeTests.sum_totient_le_either_Ioc

#print axioms B17SlopeTests.card_le_sum_totient_succ_either_Ioc

#print axioms B17SlopeTests.sum_totient_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_totient_mul_of_coprime_either_Ioc

#print axioms B17SlopeTests.sum_totient_add_card_of_prime_either_Ioc

#print axioms B17SlopeTests.sum_totient_pos_either_Ioc

#print axioms B17SlopeTests.even_sum_totient_either_Ioc

#print axioms B17SlopeTests.sum_totient_prime_pow_either_Ioc

#print axioms B17SlopeTests.sum_totient_two_pow_succ_either_Ioc

#print axioms B17SlopeTests.sum_totient_le_both_Ioc

#print axioms B17SlopeTests.card_le_sum_totient_succ_both_Ioc

#print axioms B17SlopeTests.sum_totient_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_totient_mul_of_coprime_both_Ioc

#print axioms B17SlopeTests.sum_totient_add_card_of_prime_both_Ioc

#print axioms B17SlopeTests.sum_totient_pos_both_Ioc

#print axioms B17SlopeTests.even_sum_totient_both_Ioc

#print axioms B17SlopeTests.sum_totient_prime_pow_both_Ioc

#print axioms B17SlopeTests.sum_totient_two_pow_succ_both_Ioc

#print axioms B17SlopeTests.sum_totient_le_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_totient_succ_neither_Ioc

#print axioms B17SlopeTests.sum_totient_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_totient_mul_of_coprime_neither_Ioc

#print axioms B17SlopeTests.sum_totient_add_card_of_prime_neither_Ioc

#print axioms B17SlopeTests.sum_totient_pos_neither_Ioc

#print axioms B17SlopeTests.even_sum_totient_neither_Ioc

#print axioms B17SlopeTests.sum_totient_prime_pow_neither_Ioc

#print axioms B17SlopeTests.sum_totient_two_pow_succ_neither_Ioc

#print axioms B17SlopeTests.sum_totient_le_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_totient_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_totient_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_totient_mul_of_coprime_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_totient_add_card_of_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_totient_pos_exactlyOne_Ioc

#print axioms B17SlopeTests.even_sum_totient_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_totient_prime_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_totient_two_pow_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_totient_le_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_totient_succ_arm1Only_Ioc

#print axioms B17SlopeTests.sum_totient_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_totient_mul_of_coprime_arm1Only_Ioc

#print axioms B17SlopeTests.sum_totient_add_card_of_prime_arm1Only_Ioc

#print axioms B17SlopeTests.sum_totient_pos_arm1Only_Ioc

#print axioms B17SlopeTests.even_sum_totient_arm1Only_Ioc

#print axioms B17SlopeTests.sum_totient_prime_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_totient_two_pow_succ_arm1Only_Ioc

#print axioms B17SlopeTests.sum_totient_le_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_totient_succ_arm2Only_Ioc

#print axioms B17SlopeTests.sum_totient_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_totient_mul_of_coprime_arm2Only_Ioc

#print axioms B17SlopeTests.sum_totient_add_card_of_prime_arm2Only_Ioc

#print axioms B17SlopeTests.sum_totient_pos_arm2Only_Ioc

#print axioms B17SlopeTests.even_sum_totient_arm2Only_Ioc

#print axioms B17SlopeTests.sum_totient_prime_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_totient_two_pow_succ_arm2Only_Ioc
