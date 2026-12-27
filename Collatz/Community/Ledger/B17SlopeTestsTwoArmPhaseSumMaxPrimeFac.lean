import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumRadical

/-!
# B17 slope tests: largest-prime-factor sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius, square-root, base-two logarithm,
bit-length, distinct-prime-factor, prime-factor-list length,
least-prime-factor, 2-adic multiplicity, odd-part, 2-part
and radical algebra of arbitrary nonnegative weights over
each arm phase in a horizon window.  Here are the
largest-prime-factor (`Nat.maxPrimeFac`) identities:
domination by the weight sum, exact recovery on prime
weights, cardinality below the sum for nonzero weights, the
cardinality-times-bound estimate, invariance under positive
powers, the maximum formula on products of nonzero weights,
constant prime powers, monotonicity under divisibility, and
recovery of the weight sum on weights at most one.  Weights
`f` are arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem getLastD_mem_of_ne {l : List ℕ} {d : ℕ}
    (h : l ≠ []) : l.getLastD d ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    cases l with
    | nil => simp [List.getLastD]
    | cons b l =>
      have hmem := ih (by simp)
      have heq : (a :: b :: l).getLastD d =
          (b :: l).getLastD d := rfl
      rw [heq]
      exact List.mem_cons_of_mem a hmem

private theorem maxPrimeFac_prime_eq {p : ℕ} (hp : p.Prime) :
    Nat.maxPrimeFac p = p := by
  unfold Nat.maxPrimeFac
  rw [Nat.primeFactorsList_prime hp]
  simp

private theorem one_le_maxPrimeFac_of_ne_zero {n : ℕ}
    (hn : n ≠ 0) : 1 ≤ Nat.maxPrimeFac n := by
  rcases eq_or_ne n 1 with rfl | h1
  · rw [Nat.maxPrimeFac_one]
  · have h2 : 2 ≤ n := by omega
    have hne : n.primeFactorsList ≠ [] := by
      intro h
      have hprod := Nat.prod_primeFactorsList hn
      rw [h] at hprod
      simp at hprod
      omega
    have hmem : Nat.maxPrimeFac n ∈ n.primeFactorsList := by
      unfold Nat.maxPrimeFac
      exact getLastD_mem_of_ne hne
    exact (Nat.prime_of_mem_primeFactorsList hmem).one_le

private theorem maxPrimeFac_prime_pow_eq {q c : ℕ}
    (hq : q.Prime) (hc : c ≠ 0) :
    Nat.maxPrimeFac (q ^ c) = q := by
  rw [Nat.maxPrimeFac_pow hc]
  exact maxPrimeFac_prime_eq hq

private theorem maxPrimeFac_le_of_dvd {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) :
    Nat.maxPrimeFac a ≤ Nat.maxPrimeFac b := by
  obtain ⟨k, rfl⟩ := h
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hb
  rw [Nat.maxPrimeFac_mul ha hk]
  exact le_max_left _ _

private theorem maxPrimeFac_eq_self_of_le_one {n : ℕ}
    (h : n ≤ 1) : Nat.maxPrimeFac n = n := by
  interval_cases n
  · exact Nat.maxPrimeFac_zero
  · exact Nat.maxPrimeFac_one

/-- Generic: largest-prime-factor sum over a phase is at
most the weight sum. -/
theorem sum_maxPrimeFac_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L _ => Nat.maxPrimeFac_le

/-- Generic: largest prime factor recovers the weight sum
on prime weights over a phase. -/
theorem sum_maxPrimeFac_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac (f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_congr rfl fun L hL =>
    maxPrimeFac_prime_eq (h L hL)

/-- Generic: cardinality is at most the
largest-prime-factor sum for nonzero weights over a phase. -/
theorem card_le_sum_maxPrimeFac_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac (f L) := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    one_le_maxPrimeFac_of_ne_zero (h L hL)

/-- Generic: largest-prime-factor sum over a phase is at
most cardinality times a bound. -/
theorem sum_maxPrimeFac_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      Nat.maxPrimeFac (f L) ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.maxPrimeFac (f L))
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum fun L hL => h L hL
    _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: largest prime factor is invariant under
positive powers over a phase. -/
theorem sum_maxPrimeFac_pow_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ}
    (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac ((f L) ^ c)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac (f L) :=
  Finset.sum_congr rfl fun L _ => Nat.maxPrimeFac_pow hc (f L)

/-- Generic: largest prime factor of a product of nonzero
weights is the maximum over a phase. -/
theorem sum_maxPrimeFac_mul_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0)
    (hg : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      g L ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac ((f L) * (g L))) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        max (Nat.maxPrimeFac (f L))
          (Nat.maxPrimeFac (g L)) :=
  Finset.sum_congr rfl fun L hL =>
    Nat.maxPrimeFac_mul (hf L hL) (hg L hL)

/-- Generic: a constant prime power recovers cardinality
times the prime under largest prime factor over a phase. -/
theorem sum_maxPrimeFac_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ}
    (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac (q ^ c)) =
      (Finset.filter p (Finset.Ioc J K)).card * q := by
  rw [maxPrimeFac_prime_pow_eq hq hc]
  rw [Finset.sum_const, smul_eq_mul]

/-- Generic: largest prime factor is monotone under
divisibility of nonzero weights over a phase. -/
theorem sum_maxPrimeFac_dvd_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0)
    (hg : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      g L ≠ 0)
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ∣ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac (g L) :=
  Finset.sum_le_sum fun L hL =>
    maxPrimeFac_le_of_dvd (hf L hL) (hg L hL) (h L hL)

/-- Generic: largest prime factor recovers the weight sum
on weights at most one over a phase. -/
theorem sum_maxPrimeFac_le_one_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ 1) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.maxPrimeFac (f L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_congr rfl fun L hL =>
    maxPrimeFac_eq_self_of_le_one (h L hL)


/-- sum_maxPrimeFac_le_arm1_Ioc. -/
theorem sum_maxPrimeFac_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_filter_Ioc

/-- sum_maxPrimeFac_prime_arm1_Ioc. -/
theorem sum_maxPrimeFac_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_prime_filter_Ioc h

/-- card_le_sum_maxPrimeFac_arm1_Ioc. -/
theorem card_le_sum_maxPrimeFac_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  card_le_sum_maxPrimeFac_filter_Ioc h

/-- sum_maxPrimeFac_le_card_mul_arm1_Ioc. -/
theorem sum_maxPrimeFac_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_maxPrimeFac_le_card_mul_filter_Ioc h

/-- sum_maxPrimeFac_pow_arm1_Ioc. -/
theorem sum_maxPrimeFac_pow_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  sum_maxPrimeFac_pow_filter_Ioc hc

/-- sum_maxPrimeFac_mul_arm1_Ioc. -/
theorem sum_maxPrimeFac_mul_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), max (Nat.maxPrimeFac (f L)) (Nat.maxPrimeFac (g L)) :=
  sum_maxPrimeFac_mul_filter_Ioc hf hg

/-- sum_maxPrimeFac_prime_pow_const_arm1_Ioc. -/
theorem sum_maxPrimeFac_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (q ^ c)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_maxPrimeFac_prime_pow_const_filter_Ioc hq hc

/-- sum_maxPrimeFac_dvd_le_arm1_Ioc. -/
theorem sum_maxPrimeFac_dvd_le_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (g L) :=
  sum_maxPrimeFac_dvd_le_filter_Ioc hf hg h

/-- sum_maxPrimeFac_le_one_arm1_Ioc. -/
theorem sum_maxPrimeFac_le_one_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_one_filter_Ioc h

/-- sum_maxPrimeFac_le_arm2_Ioc. -/
theorem sum_maxPrimeFac_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_filter_Ioc

/-- sum_maxPrimeFac_prime_arm2_Ioc. -/
theorem sum_maxPrimeFac_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_prime_filter_Ioc h

/-- card_le_sum_maxPrimeFac_arm2_Ioc. -/
theorem card_le_sum_maxPrimeFac_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  card_le_sum_maxPrimeFac_filter_Ioc h

/-- sum_maxPrimeFac_le_card_mul_arm2_Ioc. -/
theorem sum_maxPrimeFac_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_maxPrimeFac_le_card_mul_filter_Ioc h

/-- sum_maxPrimeFac_pow_arm2_Ioc. -/
theorem sum_maxPrimeFac_pow_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  sum_maxPrimeFac_pow_filter_Ioc hc

/-- sum_maxPrimeFac_mul_arm2_Ioc. -/
theorem sum_maxPrimeFac_mul_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), max (Nat.maxPrimeFac (f L)) (Nat.maxPrimeFac (g L)) :=
  sum_maxPrimeFac_mul_filter_Ioc hf hg

/-- sum_maxPrimeFac_prime_pow_const_arm2_Ioc. -/
theorem sum_maxPrimeFac_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (q ^ c)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_maxPrimeFac_prime_pow_const_filter_Ioc hq hc

/-- sum_maxPrimeFac_dvd_le_arm2_Ioc. -/
theorem sum_maxPrimeFac_dvd_le_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (g L) :=
  sum_maxPrimeFac_dvd_le_filter_Ioc hf hg h

/-- sum_maxPrimeFac_le_one_arm2_Ioc. -/
theorem sum_maxPrimeFac_le_one_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_one_filter_Ioc h

/-- sum_maxPrimeFac_le_either_Ioc. -/
theorem sum_maxPrimeFac_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_filter_Ioc

/-- sum_maxPrimeFac_prime_either_Ioc. -/
theorem sum_maxPrimeFac_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_prime_filter_Ioc h

/-- card_le_sum_maxPrimeFac_either_Ioc. -/
theorem card_le_sum_maxPrimeFac_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  card_le_sum_maxPrimeFac_filter_Ioc h

/-- sum_maxPrimeFac_le_card_mul_either_Ioc. -/
theorem sum_maxPrimeFac_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_maxPrimeFac_le_card_mul_filter_Ioc h

/-- sum_maxPrimeFac_pow_either_Ioc. -/
theorem sum_maxPrimeFac_pow_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  sum_maxPrimeFac_pow_filter_Ioc hc

/-- sum_maxPrimeFac_mul_either_Ioc. -/
theorem sum_maxPrimeFac_mul_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), max (Nat.maxPrimeFac (f L)) (Nat.maxPrimeFac (g L)) :=
  sum_maxPrimeFac_mul_filter_Ioc hf hg

/-- sum_maxPrimeFac_prime_pow_const_either_Ioc. -/
theorem sum_maxPrimeFac_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (q ^ c)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_maxPrimeFac_prime_pow_const_filter_Ioc hq hc

/-- sum_maxPrimeFac_dvd_le_either_Ioc. -/
theorem sum_maxPrimeFac_dvd_le_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (g L) :=
  sum_maxPrimeFac_dvd_le_filter_Ioc hf hg h

/-- sum_maxPrimeFac_le_one_either_Ioc. -/
theorem sum_maxPrimeFac_le_one_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_one_filter_Ioc h

/-- sum_maxPrimeFac_le_both_Ioc. -/
theorem sum_maxPrimeFac_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_filter_Ioc

/-- sum_maxPrimeFac_prime_both_Ioc. -/
theorem sum_maxPrimeFac_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_prime_filter_Ioc h

/-- card_le_sum_maxPrimeFac_both_Ioc. -/
theorem card_le_sum_maxPrimeFac_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  card_le_sum_maxPrimeFac_filter_Ioc h

/-- sum_maxPrimeFac_le_card_mul_both_Ioc. -/
theorem sum_maxPrimeFac_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_maxPrimeFac_le_card_mul_filter_Ioc h

/-- sum_maxPrimeFac_pow_both_Ioc. -/
theorem sum_maxPrimeFac_pow_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  sum_maxPrimeFac_pow_filter_Ioc hc

/-- sum_maxPrimeFac_mul_both_Ioc. -/
theorem sum_maxPrimeFac_mul_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), max (Nat.maxPrimeFac (f L)) (Nat.maxPrimeFac (g L)) :=
  sum_maxPrimeFac_mul_filter_Ioc hf hg

/-- sum_maxPrimeFac_prime_pow_const_both_Ioc. -/
theorem sum_maxPrimeFac_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (q ^ c)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_maxPrimeFac_prime_pow_const_filter_Ioc hq hc

/-- sum_maxPrimeFac_dvd_le_both_Ioc. -/
theorem sum_maxPrimeFac_dvd_le_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (g L) :=
  sum_maxPrimeFac_dvd_le_filter_Ioc hf hg h

/-- sum_maxPrimeFac_le_one_both_Ioc. -/
theorem sum_maxPrimeFac_le_one_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_one_filter_Ioc h

/-- sum_maxPrimeFac_le_neither_Ioc. -/
theorem sum_maxPrimeFac_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_filter_Ioc

/-- sum_maxPrimeFac_prime_neither_Ioc. -/
theorem sum_maxPrimeFac_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_prime_filter_Ioc h

/-- card_le_sum_maxPrimeFac_neither_Ioc. -/
theorem card_le_sum_maxPrimeFac_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  card_le_sum_maxPrimeFac_filter_Ioc h

/-- sum_maxPrimeFac_le_card_mul_neither_Ioc. -/
theorem sum_maxPrimeFac_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_maxPrimeFac_le_card_mul_filter_Ioc h

/-- sum_maxPrimeFac_pow_neither_Ioc. -/
theorem sum_maxPrimeFac_pow_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  sum_maxPrimeFac_pow_filter_Ioc hc

/-- sum_maxPrimeFac_mul_neither_Ioc. -/
theorem sum_maxPrimeFac_mul_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), max (Nat.maxPrimeFac (f L)) (Nat.maxPrimeFac (g L)) :=
  sum_maxPrimeFac_mul_filter_Ioc hf hg

/-- sum_maxPrimeFac_prime_pow_const_neither_Ioc. -/
theorem sum_maxPrimeFac_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (q ^ c)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_maxPrimeFac_prime_pow_const_filter_Ioc hq hc

/-- sum_maxPrimeFac_dvd_le_neither_Ioc. -/
theorem sum_maxPrimeFac_dvd_le_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (g L) :=
  sum_maxPrimeFac_dvd_le_filter_Ioc hf hg h

/-- sum_maxPrimeFac_le_one_neither_Ioc. -/
theorem sum_maxPrimeFac_le_one_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_one_filter_Ioc h

/-- sum_maxPrimeFac_le_exactlyOne_Ioc. -/
theorem sum_maxPrimeFac_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_filter_Ioc

/-- sum_maxPrimeFac_prime_exactlyOne_Ioc. -/
theorem sum_maxPrimeFac_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_prime_filter_Ioc h

/-- card_le_sum_maxPrimeFac_exactlyOne_Ioc. -/
theorem card_le_sum_maxPrimeFac_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  card_le_sum_maxPrimeFac_filter_Ioc h

/-- sum_maxPrimeFac_le_card_mul_exactlyOne_Ioc. -/
theorem sum_maxPrimeFac_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_maxPrimeFac_le_card_mul_filter_Ioc h

/-- sum_maxPrimeFac_pow_exactlyOne_Ioc. -/
theorem sum_maxPrimeFac_pow_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  sum_maxPrimeFac_pow_filter_Ioc hc

/-- sum_maxPrimeFac_mul_exactlyOne_Ioc. -/
theorem sum_maxPrimeFac_mul_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), max (Nat.maxPrimeFac (f L)) (Nat.maxPrimeFac (g L)) :=
  sum_maxPrimeFac_mul_filter_Ioc hf hg

/-- sum_maxPrimeFac_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_maxPrimeFac_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (q ^ c)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_maxPrimeFac_prime_pow_const_filter_Ioc hq hc

/-- sum_maxPrimeFac_dvd_le_exactlyOne_Ioc. -/
theorem sum_maxPrimeFac_dvd_le_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (g L) :=
  sum_maxPrimeFac_dvd_le_filter_Ioc hf hg h

/-- sum_maxPrimeFac_le_one_exactlyOne_Ioc. -/
theorem sum_maxPrimeFac_le_one_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_one_filter_Ioc h

/-- sum_maxPrimeFac_le_arm1Only_Ioc. -/
theorem sum_maxPrimeFac_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_filter_Ioc

/-- sum_maxPrimeFac_prime_arm1Only_Ioc. -/
theorem sum_maxPrimeFac_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_prime_filter_Ioc h

/-- card_le_sum_maxPrimeFac_arm1Only_Ioc. -/
theorem card_le_sum_maxPrimeFac_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  card_le_sum_maxPrimeFac_filter_Ioc h

/-- sum_maxPrimeFac_le_card_mul_arm1Only_Ioc. -/
theorem sum_maxPrimeFac_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_maxPrimeFac_le_card_mul_filter_Ioc h

/-- sum_maxPrimeFac_pow_arm1Only_Ioc. -/
theorem sum_maxPrimeFac_pow_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  sum_maxPrimeFac_pow_filter_Ioc hc

/-- sum_maxPrimeFac_mul_arm1Only_Ioc. -/
theorem sum_maxPrimeFac_mul_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), max (Nat.maxPrimeFac (f L)) (Nat.maxPrimeFac (g L)) :=
  sum_maxPrimeFac_mul_filter_Ioc hf hg

/-- sum_maxPrimeFac_prime_pow_const_arm1Only_Ioc. -/
theorem sum_maxPrimeFac_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (q ^ c)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_maxPrimeFac_prime_pow_const_filter_Ioc hq hc

/-- sum_maxPrimeFac_dvd_le_arm1Only_Ioc. -/
theorem sum_maxPrimeFac_dvd_le_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (g L) :=
  sum_maxPrimeFac_dvd_le_filter_Ioc hf hg h

/-- sum_maxPrimeFac_le_one_arm1Only_Ioc. -/
theorem sum_maxPrimeFac_le_one_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_one_filter_Ioc h

/-- sum_maxPrimeFac_le_arm2Only_Ioc. -/
theorem sum_maxPrimeFac_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_filter_Ioc

/-- sum_maxPrimeFac_prime_arm2Only_Ioc. -/
theorem sum_maxPrimeFac_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_prime_filter_Ioc h

/-- card_le_sum_maxPrimeFac_arm2Only_Ioc. -/
theorem card_le_sum_maxPrimeFac_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  card_le_sum_maxPrimeFac_filter_Ioc h

/-- sum_maxPrimeFac_le_card_mul_arm2Only_Ioc. -/
theorem sum_maxPrimeFac_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_maxPrimeFac_le_card_mul_filter_Ioc h

/-- sum_maxPrimeFac_pow_arm2Only_Ioc. -/
theorem sum_maxPrimeFac_pow_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : c ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) ^ c)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L) :=
  sum_maxPrimeFac_pow_filter_Ioc hc

/-- sum_maxPrimeFac_mul_arm2Only_Ioc. -/
theorem sum_maxPrimeFac_mul_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac ((f L) * (g L))) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), max (Nat.maxPrimeFac (f L)) (Nat.maxPrimeFac (g L)) :=
  sum_maxPrimeFac_mul_filter_Ioc hf hg

/-- sum_maxPrimeFac_prime_pow_const_arm2Only_Ioc. -/
theorem sum_maxPrimeFac_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) (hc : c ≠ 0) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (q ^ c)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * q :=
  sum_maxPrimeFac_prime_pow_const_filter_Ioc hq hc

/-- sum_maxPrimeFac_dvd_le_arm2Only_Ioc. -/
theorem sum_maxPrimeFac_dvd_le_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (hf : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0) (hg : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ≠ 0) (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ∣ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (g L) :=
  sum_maxPrimeFac_dvd_le_filter_Ioc hf hg h

/-- sum_maxPrimeFac_le_one_arm2Only_Ioc. -/
theorem sum_maxPrimeFac_le_one_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ 1) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.maxPrimeFac (f L)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_maxPrimeFac_le_one_filter_Ioc h


end B17SlopeTests

#print axioms B17SlopeTests.sum_maxPrimeFac_le_filter_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_maxPrimeFac_filter_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_pow_filter_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_mul_filter_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_dvd_le_filter_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_one_filter_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_arm1_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_maxPrimeFac_arm1_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_dvd_le_arm1_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_one_arm1_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_arm2_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_maxPrimeFac_arm2_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_dvd_le_arm2_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_one_arm2_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_either_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_maxPrimeFac_either_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_pow_either_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_mul_either_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_dvd_le_either_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_one_either_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_both_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_maxPrimeFac_both_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_pow_both_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_mul_both_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_dvd_le_both_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_one_both_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_neither_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_maxPrimeFac_neither_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_pow_neither_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_mul_neither_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_dvd_le_neither_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_one_neither_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_maxPrimeFac_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_dvd_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_one_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_maxPrimeFac_arm1Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_dvd_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_one_arm1Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_maxPrimeFac_arm2Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_prime_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_dvd_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_maxPrimeFac_le_one_arm2Only_Ioc
