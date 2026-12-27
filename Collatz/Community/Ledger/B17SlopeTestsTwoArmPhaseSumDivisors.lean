import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumTotient

/-!
# B17 slope tests: divisor sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm and totient
algebra of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the divisor-sum identities:
the weight-plus-one lower bound above one, the prime case,
positivity, domination by weight times divisor count, prime
powers, powers of two, prime divisor counts, divisor-count
lower bound, and the unit case.  Weights `f` are arbitrary;
this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: weight-plus-one is at most the divisor sum
over a phase, for weights above one. -/
theorem sum_add_one_le_sum_divisors_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), 1 < f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L + 1)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ (f L).divisors, d := by
  apply Finset.sum_le_sum
  intro L hL
  have hn := h L hL
  have h1 : 1 ∈ (f L).divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
  have hf : f L ∈ (f L).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (s := {1, f L}) (t := (f L).divisors)
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    (fun x _ _ => Nat.zero_le x)
  rw [Finset.sum_pair (by omega)] at hle
  omega

/-- Generic: for prime weights the divisor sum is the
weight sum plus the cardinality over a phase. -/
theorem sum_divisors_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ (f L).divisors, d) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) +
        (Finset.filter p (Finset.Ioc J K)).card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L hL
  have hp := h L hL
  rw [hp.divisors, Finset.sum_pair (by
    have := hp.two_le; omega)]
  omega

/-- Generic: a divisor sum of positive weights is
positive on a nonempty phase. -/
theorem sum_divisors_pos_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (hne : (Finset.filter p (Finset.Ioc J K)).Nonempty)
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ (f L).divisors, d := by
  apply Finset.sum_pos _ hne
  intro L hL
  have hf : f L ∈ (f L).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_rfl, by have := h L hL; omega⟩
  have hle := Finset.single_le_sum
    (fun d _ => Nat.zero_le d) hf
  have := h L hL
  omega

/-- Generic: a divisor sum is at most weight times
divisor count, summed over a phase. -/
theorem sum_divisors_le_mul_card_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ (f L).divisors, d) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L * (f L).divisors.card := by
  apply Finset.sum_le_sum
  intro L _
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro d hd
  rcases eq_or_ne (f L) 0 with h0 | h0
  · rw [h0] at hd; simp at hd
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
      (Nat.mem_divisors.mp hd).1

/-- Generic: a constant prime-power divisor sum over
a phase. -/
theorem sum_divisors_prime_pow_filter_Ioc
    {p : ℕ → Prop} {J K c k : ℕ} (hc : c.Prime) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ (c ^ k).divisors, d) =
      (Finset.filter p (Finset.Ioc J K)).card *
        ∑ i ∈ Finset.range (k + 1), c ^ i := by
  rw [Finset.sum_const, smul_eq_mul, Nat.divisors_prime_pow hc,
    Finset.sum_map]
  rfl

/-- Generic: divisor sums of powers of two over a
phase. -/
theorem sum_divisors_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ (2 ^ (f L)).divisors, d) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (2 ^ (f L + 1) - 1) := by
  apply Finset.sum_congr rfl
  intro L _
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  have key : ∀ m : ℕ,
      (∑ i ∈ Finset.range (m + 1), 2 ^ i) = 2 ^ (m + 1) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have h : 0 < 2 ^ (m + 1) := by positivity
      omega
  exact key (f L)

/-- Generic: prime weights have two divisors each,
summed over a phase. -/
theorem sum_card_divisors_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).divisors.card) =
      2 * (Finset.filter p (Finset.Ioc J K)).card := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (f L).divisors.card)
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 2 := by
        apply Finset.sum_congr rfl
        intro L hL
        have hp := h L hL
        rw [hp.divisors]
        exact Finset.card_pair (by have := hp.two_le; omega)
    _ = 2 * (Finset.filter p (Finset.Ioc J K)).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Generic: cardinality is at most the divisor-count
sum over a phase, for nonzero weights. -/
theorem card_le_sum_card_divisors_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≠ 0) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).divisors.card := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro L hL
  exact Finset.card_pos.mpr ⟨1,
    Nat.mem_divisors.mpr ⟨one_dvd _, h L hL⟩⟩

/-- Generic: unit weights have divisor sum one each,
summed over a phase. -/
theorem sum_divisors_one_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ (1 : ℕ).divisors, d) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  simp


/-- sum_add_one_le_sum_divisors_arm1_Ioc. -/
theorem sum_add_one_le_sum_divisors_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 < f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_add_one_le_sum_divisors_filter_Ioc h

/-- sum_divisors_prime_arm1_Ioc. -/
theorem sum_divisors_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_prime_filter_Ioc h

/-- sum_divisors_pos_arm1_Ioc. -/
theorem sum_divisors_pos_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_divisors_pos_filter_Ioc hne h

/-- sum_divisors_le_mul_card_arm1_Ioc. -/
theorem sum_divisors_le_mul_card_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * (f L).divisors.card :=
  sum_divisors_le_mul_card_filter_Ioc

/-- sum_divisors_prime_pow_arm1_Ioc. -/
theorem sum_divisors_prime_pow_arm1_Ioc {r J K c k : ℕ} (hc : c.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (c ^ k).divisors, d) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (k + 1), c ^ i :=
  sum_divisors_prime_pow_filter_Ioc hc

/-- sum_divisors_two_pow_arm1_Ioc. -/
theorem sum_divisors_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (2 ^ (f L)).divisors, d) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1) - 1) :=
  sum_divisors_two_pow_filter_Ioc

/-- sum_card_divisors_prime_arm1_Ioc. -/
theorem sum_card_divisors_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).divisors.card) = 2 * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_divisors_prime_filter_Ioc h

/-- card_le_sum_card_divisors_arm1_Ioc. -/
theorem card_le_sum_card_divisors_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).divisors.card :=
  card_le_sum_card_divisors_filter_Ioc h

/-- sum_divisors_one_arm1_Ioc. -/
theorem sum_divisors_one_arm1_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (1 : ℕ).divisors, d) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_one_filter_Ioc

/-- sum_add_one_le_sum_divisors_arm2_Ioc. -/
theorem sum_add_one_le_sum_divisors_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 < f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_add_one_le_sum_divisors_filter_Ioc h

/-- sum_divisors_prime_arm2_Ioc. -/
theorem sum_divisors_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_prime_filter_Ioc h

/-- sum_divisors_pos_arm2_Ioc. -/
theorem sum_divisors_pos_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_divisors_pos_filter_Ioc hne h

/-- sum_divisors_le_mul_card_arm2_Ioc. -/
theorem sum_divisors_le_mul_card_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * (f L).divisors.card :=
  sum_divisors_le_mul_card_filter_Ioc

/-- sum_divisors_prime_pow_arm2_Ioc. -/
theorem sum_divisors_prime_pow_arm2_Ioc {r J K c k : ℕ} (hc : c.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (c ^ k).divisors, d) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (k + 1), c ^ i :=
  sum_divisors_prime_pow_filter_Ioc hc

/-- sum_divisors_two_pow_arm2_Ioc. -/
theorem sum_divisors_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (2 ^ (f L)).divisors, d) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1) - 1) :=
  sum_divisors_two_pow_filter_Ioc

/-- sum_card_divisors_prime_arm2_Ioc. -/
theorem sum_card_divisors_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).divisors.card) = 2 * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_divisors_prime_filter_Ioc h

/-- card_le_sum_card_divisors_arm2_Ioc. -/
theorem card_le_sum_card_divisors_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).divisors.card :=
  card_le_sum_card_divisors_filter_Ioc h

/-- sum_divisors_one_arm2_Ioc. -/
theorem sum_divisors_one_arm2_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (1 : ℕ).divisors, d) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_one_filter_Ioc

/-- sum_add_one_le_sum_divisors_either_Ioc. -/
theorem sum_add_one_le_sum_divisors_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 < f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_add_one_le_sum_divisors_filter_Ioc h

/-- sum_divisors_prime_either_Ioc. -/
theorem sum_divisors_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_prime_filter_Ioc h

/-- sum_divisors_pos_either_Ioc. -/
theorem sum_divisors_pos_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_divisors_pos_filter_Ioc hne h

/-- sum_divisors_le_mul_card_either_Ioc. -/
theorem sum_divisors_le_mul_card_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * (f L).divisors.card :=
  sum_divisors_le_mul_card_filter_Ioc

/-- sum_divisors_prime_pow_either_Ioc. -/
theorem sum_divisors_prime_pow_either_Ioc {r J K c k : ℕ} (hc : c.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (c ^ k).divisors, d) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (k + 1), c ^ i :=
  sum_divisors_prime_pow_filter_Ioc hc

/-- sum_divisors_two_pow_either_Ioc. -/
theorem sum_divisors_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (2 ^ (f L)).divisors, d) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1) - 1) :=
  sum_divisors_two_pow_filter_Ioc

/-- sum_card_divisors_prime_either_Ioc. -/
theorem sum_card_divisors_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card) = 2 * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_divisors_prime_filter_Ioc h

/-- card_le_sum_card_divisors_either_Ioc. -/
theorem card_le_sum_card_divisors_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card :=
  card_le_sum_card_divisors_filter_Ioc h

/-- sum_divisors_one_either_Ioc. -/
theorem sum_divisors_one_either_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (1 : ℕ).divisors, d) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_one_filter_Ioc

/-- sum_add_one_le_sum_divisors_both_Ioc. -/
theorem sum_add_one_le_sum_divisors_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 < f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_add_one_le_sum_divisors_filter_Ioc h

/-- sum_divisors_prime_both_Ioc. -/
theorem sum_divisors_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_prime_filter_Ioc h

/-- sum_divisors_pos_both_Ioc. -/
theorem sum_divisors_pos_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_divisors_pos_filter_Ioc hne h

/-- sum_divisors_le_mul_card_both_Ioc. -/
theorem sum_divisors_le_mul_card_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * (f L).divisors.card :=
  sum_divisors_le_mul_card_filter_Ioc

/-- sum_divisors_prime_pow_both_Ioc. -/
theorem sum_divisors_prime_pow_both_Ioc {r J K c k : ℕ} (hc : c.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (c ^ k).divisors, d) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (k + 1), c ^ i :=
  sum_divisors_prime_pow_filter_Ioc hc

/-- sum_divisors_two_pow_both_Ioc. -/
theorem sum_divisors_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (2 ^ (f L)).divisors, d) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1) - 1) :=
  sum_divisors_two_pow_filter_Ioc

/-- sum_card_divisors_prime_both_Ioc. -/
theorem sum_card_divisors_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card) = 2 * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_divisors_prime_filter_Ioc h

/-- card_le_sum_card_divisors_both_Ioc. -/
theorem card_le_sum_card_divisors_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card :=
  card_le_sum_card_divisors_filter_Ioc h

/-- sum_divisors_one_both_Ioc. -/
theorem sum_divisors_one_both_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (1 : ℕ).divisors, d) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_one_filter_Ioc

/-- sum_add_one_le_sum_divisors_neither_Ioc. -/
theorem sum_add_one_le_sum_divisors_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 < f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_add_one_le_sum_divisors_filter_Ioc h

/-- sum_divisors_prime_neither_Ioc. -/
theorem sum_divisors_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_prime_filter_Ioc h

/-- sum_divisors_pos_neither_Ioc. -/
theorem sum_divisors_pos_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_divisors_pos_filter_Ioc hne h

/-- sum_divisors_le_mul_card_neither_Ioc. -/
theorem sum_divisors_le_mul_card_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * (f L).divisors.card :=
  sum_divisors_le_mul_card_filter_Ioc

/-- sum_divisors_prime_pow_neither_Ioc. -/
theorem sum_divisors_prime_pow_neither_Ioc {r J K c k : ℕ} (hc : c.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (c ^ k).divisors, d) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (k + 1), c ^ i :=
  sum_divisors_prime_pow_filter_Ioc hc

/-- sum_divisors_two_pow_neither_Ioc. -/
theorem sum_divisors_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (2 ^ (f L)).divisors, d) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1) - 1) :=
  sum_divisors_two_pow_filter_Ioc

/-- sum_card_divisors_prime_neither_Ioc. -/
theorem sum_card_divisors_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card) = 2 * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_divisors_prime_filter_Ioc h

/-- card_le_sum_card_divisors_neither_Ioc. -/
theorem card_le_sum_card_divisors_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card :=
  card_le_sum_card_divisors_filter_Ioc h

/-- sum_divisors_one_neither_Ioc. -/
theorem sum_divisors_one_neither_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (1 : ℕ).divisors, d) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_one_filter_Ioc

/-- sum_add_one_le_sum_divisors_exactlyOne_Ioc. -/
theorem sum_add_one_le_sum_divisors_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 < f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_add_one_le_sum_divisors_filter_Ioc h

/-- sum_divisors_prime_exactlyOne_Ioc. -/
theorem sum_divisors_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_prime_filter_Ioc h

/-- sum_divisors_pos_exactlyOne_Ioc. -/
theorem sum_divisors_pos_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_divisors_pos_filter_Ioc hne h

/-- sum_divisors_le_mul_card_exactlyOne_Ioc. -/
theorem sum_divisors_le_mul_card_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * (f L).divisors.card :=
  sum_divisors_le_mul_card_filter_Ioc

/-- sum_divisors_prime_pow_exactlyOne_Ioc. -/
theorem sum_divisors_prime_pow_exactlyOne_Ioc {r J K c k : ℕ} (hc : c.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (c ^ k).divisors, d) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (k + 1), c ^ i :=
  sum_divisors_prime_pow_filter_Ioc hc

/-- sum_divisors_two_pow_exactlyOne_Ioc. -/
theorem sum_divisors_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (2 ^ (f L)).divisors, d) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1) - 1) :=
  sum_divisors_two_pow_filter_Ioc

/-- sum_card_divisors_prime_exactlyOne_Ioc. -/
theorem sum_card_divisors_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card) = 2 * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_divisors_prime_filter_Ioc h

/-- card_le_sum_card_divisors_exactlyOne_Ioc. -/
theorem card_le_sum_card_divisors_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card :=
  card_le_sum_card_divisors_filter_Ioc h

/-- sum_divisors_one_exactlyOne_Ioc. -/
theorem sum_divisors_one_exactlyOne_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (1 : ℕ).divisors, d) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_one_filter_Ioc

/-- sum_add_one_le_sum_divisors_arm1Only_Ioc. -/
theorem sum_add_one_le_sum_divisors_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 < f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_add_one_le_sum_divisors_filter_Ioc h

/-- sum_divisors_prime_arm1Only_Ioc. -/
theorem sum_divisors_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_prime_filter_Ioc h

/-- sum_divisors_pos_arm1Only_Ioc. -/
theorem sum_divisors_pos_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_divisors_pos_filter_Ioc hne h

/-- sum_divisors_le_mul_card_arm1Only_Ioc. -/
theorem sum_divisors_le_mul_card_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * (f L).divisors.card :=
  sum_divisors_le_mul_card_filter_Ioc

/-- sum_divisors_prime_pow_arm1Only_Ioc. -/
theorem sum_divisors_prime_pow_arm1Only_Ioc {r J K c k : ℕ} (hc : c.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (c ^ k).divisors, d) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (k + 1), c ^ i :=
  sum_divisors_prime_pow_filter_Ioc hc

/-- sum_divisors_two_pow_arm1Only_Ioc. -/
theorem sum_divisors_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (2 ^ (f L)).divisors, d) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1) - 1) :=
  sum_divisors_two_pow_filter_Ioc

/-- sum_card_divisors_prime_arm1Only_Ioc. -/
theorem sum_card_divisors_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card) = 2 * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_divisors_prime_filter_Ioc h

/-- card_le_sum_card_divisors_arm1Only_Ioc. -/
theorem card_le_sum_card_divisors_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card :=
  card_le_sum_card_divisors_filter_Ioc h

/-- sum_divisors_one_arm1Only_Ioc. -/
theorem sum_divisors_one_arm1Only_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (1 : ℕ).divisors, d) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_one_filter_Ioc

/-- sum_add_one_le_sum_divisors_arm2Only_Ioc. -/
theorem sum_add_one_le_sum_divisors_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 < f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_add_one_le_sum_divisors_filter_Ioc h

/-- sum_divisors_prime_arm2Only_Ioc. -/
theorem sum_divisors_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) + (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_prime_filter_Ioc h

/-- sum_divisors_pos_arm2Only_Ioc. -/
theorem sum_divisors_pos_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (hne : (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 0 < f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d :=
  sum_divisors_pos_filter_Ioc hne h

/-- sum_divisors_le_mul_card_arm2Only_Ioc. -/
theorem sum_divisors_le_mul_card_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (f L).divisors, d) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * (f L).divisors.card :=
  sum_divisors_le_mul_card_filter_Ioc

/-- sum_divisors_prime_pow_arm2Only_Ioc. -/
theorem sum_divisors_prime_pow_arm2Only_Ioc {r J K c k : ℕ} (hc : c.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (c ^ k).divisors, d) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (k + 1), c ^ i :=
  sum_divisors_prime_pow_filter_Ioc hc

/-- sum_divisors_two_pow_arm2Only_Ioc. -/
theorem sum_divisors_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (2 ^ (f L)).divisors, d) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1) - 1) :=
  sum_divisors_two_pow_filter_Ioc

/-- sum_card_divisors_prime_arm2Only_Ioc. -/
theorem sum_card_divisors_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card) = 2 * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_divisors_prime_filter_Ioc h

/-- card_le_sum_card_divisors_arm2Only_Ioc. -/
theorem card_le_sum_card_divisors_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).divisors.card :=
  card_le_sum_card_divisors_filter_Ioc h

/-- sum_divisors_one_arm2Only_Ioc. -/
theorem sum_divisors_one_arm2Only_Ioc {r J K : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ (1 : ℕ).divisors, d) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divisors_one_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_add_one_le_sum_divisors_filter_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_filter_Ioc

#print axioms B17SlopeTests.sum_divisors_pos_filter_Ioc

#print axioms B17SlopeTests.sum_divisors_le_mul_card_filter_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_pow_filter_Ioc

#print axioms B17SlopeTests.sum_divisors_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_card_divisors_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_card_divisors_filter_Ioc

#print axioms B17SlopeTests.sum_divisors_one_filter_Ioc

#print axioms B17SlopeTests.sum_add_one_le_sum_divisors_arm1_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_arm1_Ioc

#print axioms B17SlopeTests.sum_divisors_pos_arm1_Ioc

#print axioms B17SlopeTests.sum_divisors_le_mul_card_arm1_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_divisors_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_card_divisors_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_card_divisors_arm1_Ioc

#print axioms B17SlopeTests.sum_divisors_one_arm1_Ioc

#print axioms B17SlopeTests.sum_add_one_le_sum_divisors_arm2_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_arm2_Ioc

#print axioms B17SlopeTests.sum_divisors_pos_arm2_Ioc

#print axioms B17SlopeTests.sum_divisors_le_mul_card_arm2_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_divisors_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_card_divisors_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_card_divisors_arm2_Ioc

#print axioms B17SlopeTests.sum_divisors_one_arm2_Ioc

#print axioms B17SlopeTests.sum_add_one_le_sum_divisors_either_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_either_Ioc

#print axioms B17SlopeTests.sum_divisors_pos_either_Ioc

#print axioms B17SlopeTests.sum_divisors_le_mul_card_either_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_pow_either_Ioc

#print axioms B17SlopeTests.sum_divisors_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_card_divisors_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_card_divisors_either_Ioc

#print axioms B17SlopeTests.sum_divisors_one_either_Ioc

#print axioms B17SlopeTests.sum_add_one_le_sum_divisors_both_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_both_Ioc

#print axioms B17SlopeTests.sum_divisors_pos_both_Ioc

#print axioms B17SlopeTests.sum_divisors_le_mul_card_both_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_pow_both_Ioc

#print axioms B17SlopeTests.sum_divisors_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_card_divisors_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_card_divisors_both_Ioc

#print axioms B17SlopeTests.sum_divisors_one_both_Ioc

#print axioms B17SlopeTests.sum_add_one_le_sum_divisors_neither_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_neither_Ioc

#print axioms B17SlopeTests.sum_divisors_pos_neither_Ioc

#print axioms B17SlopeTests.sum_divisors_le_mul_card_neither_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_pow_neither_Ioc

#print axioms B17SlopeTests.sum_divisors_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_card_divisors_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_card_divisors_neither_Ioc

#print axioms B17SlopeTests.sum_divisors_one_neither_Ioc

#print axioms B17SlopeTests.sum_add_one_le_sum_divisors_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divisors_pos_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divisors_le_mul_card_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divisors_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_card_divisors_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_card_divisors_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divisors_one_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_add_one_le_sum_divisors_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divisors_pos_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divisors_le_mul_card_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divisors_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_card_divisors_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_card_divisors_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divisors_one_arm1Only_Ioc

#print axioms B17SlopeTests.sum_add_one_le_sum_divisors_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divisors_pos_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divisors_le_mul_card_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divisors_prime_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divisors_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_card_divisors_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_card_divisors_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divisors_one_arm2Only_Ioc
