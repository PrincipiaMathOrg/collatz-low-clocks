import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumPrimeFactorsList

/-!
# B17 slope tests: least-prime-factor sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius, square-root, base-two logarithm,
bit-length, distinct-prime-factor and prime-factor-list
length algebra of arbitrary nonnegative weights over each arm
phase in a horizon window.  Here are the least-prime-factor
(`Nat.minFac`) identities: domination by the weight sum,
exact recovery on prime weights, powers of two give twice
the cardinality, twice the cardinality below the sum above
one, the cardinality-times-bound estimate, invariance under
positive powers, the minimum formula on products, constant
prime powers, and antitonicity under divisibility.  Weights
`f` are arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem minFac_le_prime_of_dvd {p m : ℕ}
    (hp : Nat.Prime p) (h : p ∣ m) : m.minFac ≤ p :=
  Nat.minFac_le_of_dvd hp.two_le h

private theorem minFac_le_self_of_pos {n : ℕ} (hn : 1 ≤ n) :
    n.minFac ≤ n :=
  Nat.minFac_le hn

private theorem two_le_minFac_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ n.minFac :=
  (Nat.minFac_prime (by omega)).two_le

private theorem minFac_prime_pow {q c : ℕ} (hq : Nat.Prime q)
    (hc : 1 ≤ c) : (q ^ c).minFac = q := by
  apply le_antisymm
  · exact minFac_le_prime_of_dvd hq (dvd_pow_self q (by omega))
  · have hprime : Nat.Prime (q ^ c).minFac :=
      Nat.minFac_prime (by
        have : 2 ≤ q ^ c := by
          calc 2 ≤ q := hq.two_le
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ c := Nat.pow_le_pow_right hq.pos hc
        omega)
    have hdvd : (q ^ c).minFac ∣ q :=
      hprime.dvd_of_dvd_pow (Nat.minFac_dvd _)
    exact le_of_eq
      ((Nat.prime_dvd_prime_iff_eq hprime hq).mp hdvd).symm

private theorem minFac_pow_eq {n c : ℕ} (hc : c ≠ 0) :
    (n ^ c).minFac = n.minFac :=
  Nat.pow_minFac hc

private theorem minFac_mul_eq_min {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) :
    (a * b).minFac = min a.minFac b.minFac := by
  apply le_antisymm
  · apply le_min
    · exact minFac_le_prime_of_dvd
        (Nat.minFac_prime (by omega))
        (dvd_trans (Nat.minFac_dvd a) (dvd_mul_right a b))
    · exact minFac_le_prime_of_dvd
        (Nat.minFac_prime (by omega))
        (dvd_trans (Nat.minFac_dvd b) (dvd_mul_left b a))
  · have hprime : Nat.Prime (a * b).minFac :=
      Nat.minFac_prime (by
        have : 2 ≤ a * b := by nlinarith
        omega)
    rcases hprime.dvd_mul.mp (Nat.minFac_dvd _) with h | h
    · exact le_trans (min_le_left _ _)
        (minFac_le_prime_of_dvd hprime h)
    · exact le_trans (min_le_right _ _)
        (minFac_le_prime_of_dvd hprime h)

private theorem minFac_le_of_dvd_of_two_le {a b : ℕ}
    (ha : 2 ≤ a) (h : a ∣ b) : b.minFac ≤ a.minFac :=
  minFac_le_prime_of_dvd (Nat.minFac_prime (by omega))
    (dvd_trans (Nat.minFac_dvd a) h)

/-- Generic: least-prime-factor sum over a phase is at most
the weight sum for positive weights. -/
theorem sum_minFac_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).minFac) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L hL => minFac_le_self_of_pos (h L hL)

/-- Generic: prime weights recover the weight sum under
least prime factor over a phase. -/
theorem sum_minFac_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).minFac) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_congr rfl fun L hL => (h L hL).minFac_eq

/-- Generic: shifted powers of two give twice the
cardinality under least prime factor over a phase. -/
theorem sum_minFac_two_pow_succ_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (2 ^ (f L + 1)).minFac) =
      2 * (Finset.filter p (Finset.Ioc J K)).card := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (2 ^ (f L + 1)).minFac)
      = ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 2 :=
        Finset.sum_congr rfl fun L _ =>
          minFac_prime_pow Nat.prime_two (by omega)
    _ = 2 * (Finset.filter p (Finset.Ioc J K)).card := by
        simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Generic: twice the cardinality is at most the
least-prime-factor sum for weights above one over a phase. -/
theorem two_mul_card_le_sum_minFac_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), 2 ≤ f L) :
    2 * (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).minFac := by
  have hcard : 2 * (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 2 := by
    simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    two_le_minFac_of_two_le (h L hL)

/-- Generic: least-prime-factor sum over a phase is at most
cardinality times a bound. -/
theorem sum_minFac_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L ∧ f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).minFac) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (f L).minFac)
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum fun L hL =>
          le_trans (minFac_le_self_of_pos (h L hL).1) (h L hL).2
    _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: least prime factor is invariant under positive
powers over a phase. -/
theorem sum_minFac_pow_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ((f L) ^ c).minFac) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).minFac :=
  Finset.sum_congr rfl fun L _ => minFac_pow_eq hc

/-- Generic: least prime factor of a product is the minimum
of the least prime factors over a phase. -/
theorem sum_minFac_mul_eq_min_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      2 ≤ f L ∧ 2 ≤ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ((f L) * (g L)).minFac) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        min (f L).minFac (g L).minFac :=
  Finset.sum_congr rfl fun L hL =>
    minFac_mul_eq_min (h L hL).1 (h L hL).2

/-- Generic: a constant prime power recovers cardinality
times the prime under least prime factor over a phase. -/
theorem sum_minFac_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ}
    (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (q ^ c).minFac) =
      (Finset.filter p (Finset.Ioc J K)).card * q := by
  rw [minFac_prime_pow hq hc]
  simp [Finset.sum_const, smul_eq_mul]

/-- Generic: least prime factor is antitone under
divisibility over a phase. -/
theorem sum_minFac_dvd_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      2 ≤ f L ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (g L).minFac) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).minFac :=
  Finset.sum_le_sum fun L hL =>
    minFac_le_of_dvd_of_two_le (h L hL).1 (h L hL).2


/-- sum_minFac_le_arm1_Ioc. -/
theorem sum_minFac_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_le_filter_Ioc h

/-- sum_minFac_prime_arm1_Ioc. -/
theorem sum_minFac_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_prime_filter_Ioc h

/-- sum_minFac_two_pow_succ_arm1_Ioc. -/
theorem sum_minFac_two_pow_succ_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1)).minFac) = 2 * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_minFac_two_pow_succ_filter_Ioc

/-- two_mul_card_le_sum_minFac_arm1_Ioc. -/
theorem two_mul_card_le_sum_minFac_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    2 * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  two_mul_card_le_sum_minFac_filter_Ioc h

/-- sum_minFac_le_card_mul_arm1_Ioc. -/
theorem sum_minFac_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L ∧ f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_minFac_le_card_mul_filter_Ioc h

/-- sum_minFac_pow_arm1_Ioc. -/
theorem sum_minFac_pow_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_pow_filter_Ioc hc

/-- sum_minFac_mul_eq_min_arm1_Ioc. -/
theorem sum_minFac_mul_eq_min_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ 2 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L).minFac (g L).minFac :=
  sum_minFac_mul_eq_min_filter_Ioc h

/-- sum_minFac_prime_pow_const_arm1_Ioc. -/
theorem sum_minFac_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (q ^ c).minFac) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_minFac_prime_pow_const_filter_Ioc hq hc

/-- sum_minFac_dvd_le_arm1_Ioc. -/
theorem sum_minFac_dvd_le_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (g L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_dvd_le_filter_Ioc h

/-- sum_minFac_le_arm2_Ioc. -/
theorem sum_minFac_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_le_filter_Ioc h

/-- sum_minFac_prime_arm2_Ioc. -/
theorem sum_minFac_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_prime_filter_Ioc h

/-- sum_minFac_two_pow_succ_arm2_Ioc. -/
theorem sum_minFac_two_pow_succ_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1)).minFac) = 2 * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_minFac_two_pow_succ_filter_Ioc

/-- two_mul_card_le_sum_minFac_arm2_Ioc. -/
theorem two_mul_card_le_sum_minFac_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    2 * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  two_mul_card_le_sum_minFac_filter_Ioc h

/-- sum_minFac_le_card_mul_arm2_Ioc. -/
theorem sum_minFac_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L ∧ f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_minFac_le_card_mul_filter_Ioc h

/-- sum_minFac_pow_arm2_Ioc. -/
theorem sum_minFac_pow_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_pow_filter_Ioc hc

/-- sum_minFac_mul_eq_min_arm2_Ioc. -/
theorem sum_minFac_mul_eq_min_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ 2 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L).minFac (g L).minFac :=
  sum_minFac_mul_eq_min_filter_Ioc h

/-- sum_minFac_prime_pow_const_arm2_Ioc. -/
theorem sum_minFac_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (q ^ c).minFac) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_minFac_prime_pow_const_filter_Ioc hq hc

/-- sum_minFac_dvd_le_arm2_Ioc. -/
theorem sum_minFac_dvd_le_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (g L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_dvd_le_filter_Ioc h

/-- sum_minFac_le_either_Ioc. -/
theorem sum_minFac_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_le_filter_Ioc h

/-- sum_minFac_prime_either_Ioc. -/
theorem sum_minFac_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_prime_filter_Ioc h

/-- sum_minFac_two_pow_succ_either_Ioc. -/
theorem sum_minFac_two_pow_succ_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1)).minFac) = 2 * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_minFac_two_pow_succ_filter_Ioc

/-- two_mul_card_le_sum_minFac_either_Ioc. -/
theorem two_mul_card_le_sum_minFac_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    2 * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  two_mul_card_le_sum_minFac_filter_Ioc h

/-- sum_minFac_le_card_mul_either_Ioc. -/
theorem sum_minFac_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L ∧ f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_minFac_le_card_mul_filter_Ioc h

/-- sum_minFac_pow_either_Ioc. -/
theorem sum_minFac_pow_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).minFac) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_pow_filter_Ioc hc

/-- sum_minFac_mul_eq_min_either_Ioc. -/
theorem sum_minFac_mul_eq_min_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ 2 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).minFac) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L).minFac (g L).minFac :=
  sum_minFac_mul_eq_min_filter_Ioc h

/-- sum_minFac_prime_pow_const_either_Ioc. -/
theorem sum_minFac_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (q ^ c).minFac) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_minFac_prime_pow_const_filter_Ioc hq hc

/-- sum_minFac_dvd_le_either_Ioc. -/
theorem sum_minFac_dvd_le_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (g L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_dvd_le_filter_Ioc h

/-- sum_minFac_le_both_Ioc. -/
theorem sum_minFac_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_le_filter_Ioc h

/-- sum_minFac_prime_both_Ioc. -/
theorem sum_minFac_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).minFac) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_prime_filter_Ioc h

/-- sum_minFac_two_pow_succ_both_Ioc. -/
theorem sum_minFac_two_pow_succ_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1)).minFac) = 2 * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_minFac_two_pow_succ_filter_Ioc

/-- two_mul_card_le_sum_minFac_both_Ioc. -/
theorem two_mul_card_le_sum_minFac_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    2 * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  two_mul_card_le_sum_minFac_filter_Ioc h

/-- sum_minFac_le_card_mul_both_Ioc. -/
theorem sum_minFac_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L ∧ f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_minFac_le_card_mul_filter_Ioc h

/-- sum_minFac_pow_both_Ioc. -/
theorem sum_minFac_pow_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).minFac) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_pow_filter_Ioc hc

/-- sum_minFac_mul_eq_min_both_Ioc. -/
theorem sum_minFac_mul_eq_min_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ 2 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).minFac) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L).minFac (g L).minFac :=
  sum_minFac_mul_eq_min_filter_Ioc h

/-- sum_minFac_prime_pow_const_both_Ioc. -/
theorem sum_minFac_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (q ^ c).minFac) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_minFac_prime_pow_const_filter_Ioc hq hc

/-- sum_minFac_dvd_le_both_Ioc. -/
theorem sum_minFac_dvd_le_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (g L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_dvd_le_filter_Ioc h

/-- sum_minFac_le_neither_Ioc. -/
theorem sum_minFac_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_le_filter_Ioc h

/-- sum_minFac_prime_neither_Ioc. -/
theorem sum_minFac_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_prime_filter_Ioc h

/-- sum_minFac_two_pow_succ_neither_Ioc. -/
theorem sum_minFac_two_pow_succ_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1)).minFac) = 2 * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_minFac_two_pow_succ_filter_Ioc

/-- two_mul_card_le_sum_minFac_neither_Ioc. -/
theorem two_mul_card_le_sum_minFac_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    2 * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  two_mul_card_le_sum_minFac_filter_Ioc h

/-- sum_minFac_le_card_mul_neither_Ioc. -/
theorem sum_minFac_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L ∧ f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_minFac_le_card_mul_filter_Ioc h

/-- sum_minFac_pow_neither_Ioc. -/
theorem sum_minFac_pow_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).minFac) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_pow_filter_Ioc hc

/-- sum_minFac_mul_eq_min_neither_Ioc. -/
theorem sum_minFac_mul_eq_min_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ 2 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).minFac) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L).minFac (g L).minFac :=
  sum_minFac_mul_eq_min_filter_Ioc h

/-- sum_minFac_prime_pow_const_neither_Ioc. -/
theorem sum_minFac_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (q ^ c).minFac) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_minFac_prime_pow_const_filter_Ioc hq hc

/-- sum_minFac_dvd_le_neither_Ioc. -/
theorem sum_minFac_dvd_le_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (g L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_dvd_le_filter_Ioc h

/-- sum_minFac_le_exactlyOne_Ioc. -/
theorem sum_minFac_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_le_filter_Ioc h

/-- sum_minFac_prime_exactlyOne_Ioc. -/
theorem sum_minFac_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).minFac) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_prime_filter_Ioc h

/-- sum_minFac_two_pow_succ_exactlyOne_Ioc. -/
theorem sum_minFac_two_pow_succ_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1)).minFac) = 2 * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_minFac_two_pow_succ_filter_Ioc

/-- two_mul_card_le_sum_minFac_exactlyOne_Ioc. -/
theorem two_mul_card_le_sum_minFac_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    2 * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  two_mul_card_le_sum_minFac_filter_Ioc h

/-- sum_minFac_le_card_mul_exactlyOne_Ioc. -/
theorem sum_minFac_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L ∧ f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_minFac_le_card_mul_filter_Ioc h

/-- sum_minFac_pow_exactlyOne_Ioc. -/
theorem sum_minFac_pow_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).minFac) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_pow_filter_Ioc hc

/-- sum_minFac_mul_eq_min_exactlyOne_Ioc. -/
theorem sum_minFac_mul_eq_min_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ 2 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).minFac) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L).minFac (g L).minFac :=
  sum_minFac_mul_eq_min_filter_Ioc h

/-- sum_minFac_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_minFac_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (q ^ c).minFac) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_minFac_prime_pow_const_filter_Ioc hq hc

/-- sum_minFac_dvd_le_exactlyOne_Ioc. -/
theorem sum_minFac_dvd_le_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (g L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_dvd_le_filter_Ioc h

/-- sum_minFac_le_arm1Only_Ioc. -/
theorem sum_minFac_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_le_filter_Ioc h

/-- sum_minFac_prime_arm1Only_Ioc. -/
theorem sum_minFac_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_prime_filter_Ioc h

/-- sum_minFac_two_pow_succ_arm1Only_Ioc. -/
theorem sum_minFac_two_pow_succ_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1)).minFac) = 2 * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_minFac_two_pow_succ_filter_Ioc

/-- two_mul_card_le_sum_minFac_arm1Only_Ioc. -/
theorem two_mul_card_le_sum_minFac_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    2 * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  two_mul_card_le_sum_minFac_filter_Ioc h

/-- sum_minFac_le_card_mul_arm1Only_Ioc. -/
theorem sum_minFac_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L ∧ f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_minFac_le_card_mul_filter_Ioc h

/-- sum_minFac_pow_arm1Only_Ioc. -/
theorem sum_minFac_pow_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_pow_filter_Ioc hc

/-- sum_minFac_mul_eq_min_arm1Only_Ioc. -/
theorem sum_minFac_mul_eq_min_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ 2 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L).minFac (g L).minFac :=
  sum_minFac_mul_eq_min_filter_Ioc h

/-- sum_minFac_prime_pow_const_arm1Only_Ioc. -/
theorem sum_minFac_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (q ^ c).minFac) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_minFac_prime_pow_const_filter_Ioc hq hc

/-- sum_minFac_dvd_le_arm1Only_Ioc. -/
theorem sum_minFac_dvd_le_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (g L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_dvd_le_filter_Ioc h

/-- sum_minFac_le_arm2Only_Ioc. -/
theorem sum_minFac_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_le_filter_Ioc h

/-- sum_minFac_prime_arm2Only_Ioc. -/
theorem sum_minFac_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_minFac_prime_filter_Ioc h

/-- sum_minFac_two_pow_succ_arm2Only_Ioc. -/
theorem sum_minFac_two_pow_succ_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L + 1)).minFac) = 2 * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_minFac_two_pow_succ_filter_Ioc

/-- two_mul_card_le_sum_minFac_arm2Only_Ioc. -/
theorem two_mul_card_le_sum_minFac_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    2 * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  two_mul_card_le_sum_minFac_filter_Ioc h

/-- sum_minFac_le_card_mul_arm2Only_Ioc. -/
theorem sum_minFac_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L ∧ f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_minFac_le_card_mul_filter_Ioc h

/-- sum_minFac_pow_arm2Only_Ioc. -/
theorem sum_minFac_pow_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_pow_filter_Ioc hc

/-- sum_minFac_mul_eq_min_arm2Only_Ioc. -/
theorem sum_minFac_mul_eq_min_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ 2 ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).minFac) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L).minFac (g L).minFac :=
  sum_minFac_mul_eq_min_filter_Ioc h

/-- sum_minFac_prime_pow_const_arm2Only_Ioc. -/
theorem sum_minFac_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (q ^ c).minFac) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_minFac_prime_pow_const_filter_Ioc hq hc

/-- sum_minFac_dvd_le_arm2Only_Ioc. -/
theorem sum_minFac_dvd_le_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L ∧ f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (g L).minFac) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).minFac :=
  sum_minFac_dvd_le_filter_Ioc h


end B17SlopeTests

#print axioms B17SlopeTests.sum_minFac_le_filter_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_filter_Ioc

#print axioms B17SlopeTests.sum_minFac_two_pow_succ_filter_Ioc

#print axioms B17SlopeTests.two_mul_card_le_sum_minFac_filter_Ioc

#print axioms B17SlopeTests.sum_minFac_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_minFac_pow_filter_Ioc

#print axioms B17SlopeTests.sum_minFac_mul_eq_min_filter_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_minFac_dvd_le_filter_Ioc

#print axioms B17SlopeTests.sum_minFac_le_arm1_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_arm1_Ioc

#print axioms B17SlopeTests.sum_minFac_two_pow_succ_arm1_Ioc

#print axioms B17SlopeTests.two_mul_card_le_sum_minFac_arm1_Ioc

#print axioms B17SlopeTests.sum_minFac_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_minFac_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_minFac_mul_eq_min_arm1_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_minFac_dvd_le_arm1_Ioc

#print axioms B17SlopeTests.sum_minFac_le_arm2_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_arm2_Ioc

#print axioms B17SlopeTests.sum_minFac_two_pow_succ_arm2_Ioc

#print axioms B17SlopeTests.two_mul_card_le_sum_minFac_arm2_Ioc

#print axioms B17SlopeTests.sum_minFac_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_minFac_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_minFac_mul_eq_min_arm2_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_minFac_dvd_le_arm2_Ioc

#print axioms B17SlopeTests.sum_minFac_le_either_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_either_Ioc

#print axioms B17SlopeTests.sum_minFac_two_pow_succ_either_Ioc

#print axioms B17SlopeTests.two_mul_card_le_sum_minFac_either_Ioc

#print axioms B17SlopeTests.sum_minFac_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_minFac_pow_either_Ioc

#print axioms B17SlopeTests.sum_minFac_mul_eq_min_either_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_minFac_dvd_le_either_Ioc

#print axioms B17SlopeTests.sum_minFac_le_both_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_both_Ioc

#print axioms B17SlopeTests.sum_minFac_two_pow_succ_both_Ioc

#print axioms B17SlopeTests.two_mul_card_le_sum_minFac_both_Ioc

#print axioms B17SlopeTests.sum_minFac_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_minFac_pow_both_Ioc

#print axioms B17SlopeTests.sum_minFac_mul_eq_min_both_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_minFac_dvd_le_both_Ioc

#print axioms B17SlopeTests.sum_minFac_le_neither_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_neither_Ioc

#print axioms B17SlopeTests.sum_minFac_two_pow_succ_neither_Ioc

#print axioms B17SlopeTests.two_mul_card_le_sum_minFac_neither_Ioc

#print axioms B17SlopeTests.sum_minFac_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_minFac_pow_neither_Ioc

#print axioms B17SlopeTests.sum_minFac_mul_eq_min_neither_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_minFac_dvd_le_neither_Ioc

#print axioms B17SlopeTests.sum_minFac_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_minFac_two_pow_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.two_mul_card_le_sum_minFac_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_minFac_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_minFac_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_minFac_mul_eq_min_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_minFac_dvd_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_minFac_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_arm1Only_Ioc

#print axioms B17SlopeTests.sum_minFac_two_pow_succ_arm1Only_Ioc

#print axioms B17SlopeTests.two_mul_card_le_sum_minFac_arm1Only_Ioc

#print axioms B17SlopeTests.sum_minFac_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_minFac_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_minFac_mul_eq_min_arm1Only_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_minFac_dvd_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_minFac_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_arm2Only_Ioc

#print axioms B17SlopeTests.sum_minFac_two_pow_succ_arm2Only_Ioc

#print axioms B17SlopeTests.two_mul_card_le_sum_minFac_arm2Only_Ioc

#print axioms B17SlopeTests.sum_minFac_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_minFac_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_minFac_mul_eq_min_arm2Only_Ioc

#print axioms B17SlopeTests.sum_minFac_prime_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_minFac_dvd_le_arm2Only_Ioc
