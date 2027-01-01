import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumAliquot

/-!
# B17 slope tests: divisor-square sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered many arithmetic
functions of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the divisor-square identities:
domination by the squared divisor sum, prime weights recover
cardinality plus weight squares, cardinality below the sum for
positive weights, the cardinality-times-bound estimate, exact
recovery on powers of two, weight squares below the sum,
constant powers of two, vanishing on zero weights, and
constant prime powers.  Weights `f` are arbitrary; this is
not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem divSq_prime_eq {p : ℕ} (hp : p.Prime) :
    (∑ d ∈ Nat.divisors p, d ^ 2) = 1 + p ^ 2 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
  norm_num

private theorem one_le_divSq {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ∑ d ∈ Nat.divisors n, d ^ 2 := by
  have h1 : 1 ∈ Nat.divisors n :=
    Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  calc 1 = 1 ^ 2 := by norm_num
  _ ≤ ∑ d ∈ Nat.divisors n, d ^ 2 :=
      Finset.single_le_sum (f := fun d => d ^ 2)
        (fun d _ => Nat.zero_le _) h1

private theorem divSq_le_divisors_sq (n : ℕ) :
    (∑ d ∈ Nat.divisors n, d ^ 2) ≤
      (∑ d ∈ Nat.divisors n, d) ^ 2 := by
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  have hdle : d ≤ ∑ x ∈ Nat.divisors n, x :=
    Finset.single_le_sum (f := fun x => x)
      (fun x _ => Nat.zero_le _) hd
  calc d ^ 2 = d * d := by ring
  _ ≤ d * ∑ x ∈ Nat.divisors n, x :=
      Nat.mul_le_mul_left d hdle

private theorem divSq_prime_pow_eq {q c : ℕ} (hq : q.Prime) :
    (∑ d ∈ Nat.divisors (q ^ c), d ^ 2) =
      ∑ i ∈ Finset.range (c + 1), (q ^ 2) ^ i := by
  rw [Nat.divisors_prime_pow hq, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem three_mul_divSq_two_pow (c : ℕ) :
    3 * (∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) =
      4 ^ (c + 1) - 1 := by
  rw [divSq_prime_pow_eq Nat.prime_two]
  have key : ∀ m : ℕ,
      3 * (∑ i ∈ Finset.range (m + 1), (2 ^ 2) ^ i) =
        4 ^ (m + 1) - 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      have h1 : (2 ^ 2) ^ (m + 1) = 4 ^ (m + 1) := by
        norm_num
      have h2 : 4 ^ (m + 1 + 1) = 4 * 4 ^ (m + 1) := by
        rw [pow_succ]; ring
      have hpos : 0 < 4 ^ (m + 1) := by positivity
      omega
  exact key c

private theorem weight_sq_le_divSq {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 ≤ ∑ d ∈ Nat.divisors n, d ^ 2 := by
  have hn' : n ∈ Nat.divisors n :=
    Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  exact Finset.single_le_sum (f := fun d => d ^ 2)
    (fun d _ => Nat.zero_le _) hn'

private theorem divSq_zero_eq :
    (∑ d ∈ Nat.divisors 0, d ^ 2) = 0 := by
  rw [Nat.divisors_zero]; simp

/-- Generic: divisor-square sum dominated by squared
divisor sum over a phase. -/
theorem sum_divSq_le_sum_divisors_sq_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (f L), d ^ 2) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (∑ d ∈ Nat.divisors (f L), d) ^ 2 :=
  Finset.sum_le_sum fun L _ => divSq_le_divisors_sq (f L)

/-- Generic: prime weights recover cardinality plus
weight squares under divisor-square sum over a phase. -/
theorem sum_divSq_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (f L), d ^ 2) =
      (Finset.filter p (Finset.Ioc J K)).card +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L) ^ 2 := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun L hL =>
    divSq_prime_eq (h L hL)

/-- Generic: cardinality at most divisor-square sum for
positive weights over a phase. -/
theorem card_le_sum_divSq_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (f L), d ^ 2 := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL => one_le_divSq (h L hL)

/-- Generic: divisor-square sum at most cardinality
times a bound over a phase. -/
theorem sum_divSq_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (∑ d ∈ Nat.divisors (f L), d ^ 2) ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (f L), d ^ 2) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc _ ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum h
  _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: three times divisor-square sum on powers
of two over a phase. -/
theorem three_mul_sum_divSq_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    3 * (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (2 ^ (f L)), d ^ 2) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (4 ^ (f L + 1) - 1) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun L _ =>
    three_mul_divSq_two_pow (f L)

/-- Generic: weight squares below divisor-square sum
for positive weights over a phase. -/
theorem sum_weight_sq_le_sum_divSq_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L) ^ 2) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (f L), d ^ 2 :=
  Finset.sum_le_sum fun L hL => weight_sq_le_divSq (h L hL)

/-- Generic: constant power of two divisor-square sum
over a phase. -/
theorem three_mul_sum_divSq_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    3 * (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (4 ^ (c + 1) - 1) := by
  rw [Finset.sum_const, smul_eq_mul]
  have h := three_mul_divSq_two_pow c
  calc 3 * ((Finset.filter p (Finset.Ioc J K)).card *
        ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (3 * ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) := by ring
  _ = (Finset.filter p (Finset.Ioc J K)).card *
        (4 ^ (c + 1) - 1) := by rw [h]

/-- Generic: divisor-square sum vanishes on zero
weights over a phase. -/
theorem sum_divSq_eq_zero_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L = 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (f L), d ^ 2) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  rw [h L hL]
  exact divSq_zero_eq

/-- Generic: constant prime power divisor-square sum
over a phase. -/
theorem sum_divSq_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        ∑ d ∈ Nat.divisors (q ^ c), d ^ 2) =
      (Finset.filter p (Finset.Ioc J K)).card *
        ∑ i ∈ Finset.range (c + 1), (q ^ 2) ^ i := by
  rw [Finset.sum_const, smul_eq_mul, divSq_prime_pow_eq hq]

/-- sum_divSq_le_sum_divisors_sq_arm1_Ioc. -/
theorem sum_divSq_le_sum_divisors_sq_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 2 :=
  sum_divSq_le_sum_divisors_sq_filter_Ioc

/-- sum_divSq_prime_arm1_Ioc. -/
theorem sum_divSq_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L) ^ 2 :=
  sum_divSq_prime_filter_Ioc h

/-- card_le_sum_divSq_arm1_Ioc. -/
theorem card_le_sum_divSq_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  card_le_sum_divSq_filter_Ioc h

/-- sum_divSq_le_card_mul_arm1_Ioc. -/
theorem sum_divSq_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divSq_le_card_mul_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_arm1_Ioc. -/
theorem three_mul_sum_divSq_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    3 * (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ (f L)), d ^ 2) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (4 ^ (f L + 1) - 1) :=
  three_mul_sum_divSq_two_pow_filter_Ioc

/-- sum_weight_sq_le_sum_divSq_arm1_Ioc. -/
theorem sum_weight_sq_le_sum_divSq_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  sum_weight_sq_le_sum_divSq_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_const_arm1_Ioc. -/
theorem three_mul_sum_divSq_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    3 * (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (4 ^ (c + 1) - 1) :=
  three_mul_sum_divSq_two_pow_const_filter_Ioc

/-- sum_divSq_eq_zero_arm1_Ioc. -/
theorem sum_divSq_eq_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = 0 :=
  sum_divSq_eq_zero_filter_Ioc h

/-- sum_divSq_prime_pow_const_arm1_Ioc. -/
theorem sum_divSq_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (q ^ c), d ^ 2) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (c + 1), (q ^ 2) ^ i :=
  sum_divSq_prime_pow_const_filter_Ioc hq

/-- sum_divSq_le_sum_divisors_sq_arm2_Ioc. -/
theorem sum_divSq_le_sum_divisors_sq_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 2 :=
  sum_divSq_le_sum_divisors_sq_filter_Ioc

/-- sum_divSq_prime_arm2_Ioc. -/
theorem sum_divSq_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L) ^ 2 :=
  sum_divSq_prime_filter_Ioc h

/-- card_le_sum_divSq_arm2_Ioc. -/
theorem card_le_sum_divSq_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  card_le_sum_divSq_filter_Ioc h

/-- sum_divSq_le_card_mul_arm2_Ioc. -/
theorem sum_divSq_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divSq_le_card_mul_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_arm2_Ioc. -/
theorem three_mul_sum_divSq_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    3 * (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ (f L)), d ^ 2) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (4 ^ (f L + 1) - 1) :=
  three_mul_sum_divSq_two_pow_filter_Ioc

/-- sum_weight_sq_le_sum_divSq_arm2_Ioc. -/
theorem sum_weight_sq_le_sum_divSq_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  sum_weight_sq_le_sum_divSq_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_const_arm2_Ioc. -/
theorem three_mul_sum_divSq_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    3 * (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (4 ^ (c + 1) - 1) :=
  three_mul_sum_divSq_two_pow_const_filter_Ioc

/-- sum_divSq_eq_zero_arm2_Ioc. -/
theorem sum_divSq_eq_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = 0 :=
  sum_divSq_eq_zero_filter_Ioc h

/-- sum_divSq_prime_pow_const_arm2_Ioc. -/
theorem sum_divSq_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (q ^ c), d ^ 2) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (c + 1), (q ^ 2) ^ i :=
  sum_divSq_prime_pow_const_filter_Ioc hq

/-- sum_divSq_le_sum_divisors_sq_either_Ioc. -/
theorem sum_divSq_le_sum_divisors_sq_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 2 :=
  sum_divSq_le_sum_divisors_sq_filter_Ioc

/-- sum_divSq_prime_either_Ioc. -/
theorem sum_divSq_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2 :=
  sum_divSq_prime_filter_Ioc h

/-- card_le_sum_divSq_either_Ioc. -/
theorem card_le_sum_divSq_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  card_le_sum_divSq_filter_Ioc h

/-- sum_divSq_le_card_mul_either_Ioc. -/
theorem sum_divSq_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divSq_le_card_mul_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_either_Ioc. -/
theorem three_mul_sum_divSq_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    3 * (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ (f L)), d ^ 2) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (4 ^ (f L + 1) - 1) :=
  three_mul_sum_divSq_two_pow_filter_Ioc

/-- sum_weight_sq_le_sum_divSq_either_Ioc. -/
theorem sum_weight_sq_le_sum_divSq_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  sum_weight_sq_le_sum_divSq_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_const_either_Ioc. -/
theorem three_mul_sum_divSq_two_pow_const_either_Ioc {r J K c : ℕ} :
    3 * (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (4 ^ (c + 1) - 1) :=
  three_mul_sum_divSq_two_pow_const_filter_Ioc

/-- sum_divSq_eq_zero_either_Ioc. -/
theorem sum_divSq_eq_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = 0 :=
  sum_divSq_eq_zero_filter_Ioc h

/-- sum_divSq_prime_pow_const_either_Ioc. -/
theorem sum_divSq_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (q ^ c), d ^ 2) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (c + 1), (q ^ 2) ^ i :=
  sum_divSq_prime_pow_const_filter_Ioc hq

/-- sum_divSq_le_sum_divisors_sq_both_Ioc. -/
theorem sum_divSq_le_sum_divisors_sq_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 2 :=
  sum_divSq_le_sum_divisors_sq_filter_Ioc

/-- sum_divSq_prime_both_Ioc. -/
theorem sum_divSq_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2 :=
  sum_divSq_prime_filter_Ioc h

/-- card_le_sum_divSq_both_Ioc. -/
theorem card_le_sum_divSq_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  card_le_sum_divSq_filter_Ioc h

/-- sum_divSq_le_card_mul_both_Ioc. -/
theorem sum_divSq_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divSq_le_card_mul_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_both_Ioc. -/
theorem three_mul_sum_divSq_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    3 * (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ (f L)), d ^ 2) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (4 ^ (f L + 1) - 1) :=
  three_mul_sum_divSq_two_pow_filter_Ioc

/-- sum_weight_sq_le_sum_divSq_both_Ioc. -/
theorem sum_weight_sq_le_sum_divSq_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  sum_weight_sq_le_sum_divSq_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_const_both_Ioc. -/
theorem three_mul_sum_divSq_two_pow_const_both_Ioc {r J K c : ℕ} :
    3 * (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (4 ^ (c + 1) - 1) :=
  three_mul_sum_divSq_two_pow_const_filter_Ioc

/-- sum_divSq_eq_zero_both_Ioc. -/
theorem sum_divSq_eq_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = 0 :=
  sum_divSq_eq_zero_filter_Ioc h

/-- sum_divSq_prime_pow_const_both_Ioc. -/
theorem sum_divSq_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (q ^ c), d ^ 2) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (c + 1), (q ^ 2) ^ i :=
  sum_divSq_prime_pow_const_filter_Ioc hq

/-- sum_divSq_le_sum_divisors_sq_neither_Ioc. -/
theorem sum_divSq_le_sum_divisors_sq_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 2 :=
  sum_divSq_le_sum_divisors_sq_filter_Ioc

/-- sum_divSq_prime_neither_Ioc. -/
theorem sum_divSq_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2 :=
  sum_divSq_prime_filter_Ioc h

/-- card_le_sum_divSq_neither_Ioc. -/
theorem card_le_sum_divSq_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  card_le_sum_divSq_filter_Ioc h

/-- sum_divSq_le_card_mul_neither_Ioc. -/
theorem sum_divSq_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divSq_le_card_mul_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_neither_Ioc. -/
theorem three_mul_sum_divSq_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    3 * (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ (f L)), d ^ 2) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (4 ^ (f L + 1) - 1) :=
  three_mul_sum_divSq_two_pow_filter_Ioc

/-- sum_weight_sq_le_sum_divSq_neither_Ioc. -/
theorem sum_weight_sq_le_sum_divSq_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  sum_weight_sq_le_sum_divSq_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_const_neither_Ioc. -/
theorem three_mul_sum_divSq_two_pow_const_neither_Ioc {r J K c : ℕ} :
    3 * (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (4 ^ (c + 1) - 1) :=
  three_mul_sum_divSq_two_pow_const_filter_Ioc

/-- sum_divSq_eq_zero_neither_Ioc. -/
theorem sum_divSq_eq_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = 0 :=
  sum_divSq_eq_zero_filter_Ioc h

/-- sum_divSq_prime_pow_const_neither_Ioc. -/
theorem sum_divSq_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (q ^ c), d ^ 2) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (c + 1), (q ^ 2) ^ i :=
  sum_divSq_prime_pow_const_filter_Ioc hq

/-- sum_divSq_le_sum_divisors_sq_exactlyOne_Ioc. -/
theorem sum_divSq_le_sum_divisors_sq_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 2 :=
  sum_divSq_le_sum_divisors_sq_filter_Ioc

/-- sum_divSq_prime_exactlyOne_Ioc. -/
theorem sum_divSq_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2 :=
  sum_divSq_prime_filter_Ioc h

/-- card_le_sum_divSq_exactlyOne_Ioc. -/
theorem card_le_sum_divSq_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  card_le_sum_divSq_filter_Ioc h

/-- sum_divSq_le_card_mul_exactlyOne_Ioc. -/
theorem sum_divSq_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divSq_le_card_mul_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_exactlyOne_Ioc. -/
theorem three_mul_sum_divSq_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    3 * (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ (f L)), d ^ 2) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (4 ^ (f L + 1) - 1) :=
  three_mul_sum_divSq_two_pow_filter_Ioc

/-- sum_weight_sq_le_sum_divSq_exactlyOne_Ioc. -/
theorem sum_weight_sq_le_sum_divSq_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  sum_weight_sq_le_sum_divSq_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_const_exactlyOne_Ioc. -/
theorem three_mul_sum_divSq_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    3 * (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (4 ^ (c + 1) - 1) :=
  three_mul_sum_divSq_two_pow_const_filter_Ioc

/-- sum_divSq_eq_zero_exactlyOne_Ioc. -/
theorem sum_divSq_eq_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = 0 :=
  sum_divSq_eq_zero_filter_Ioc h

/-- sum_divSq_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_divSq_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (q ^ c), d ^ 2) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (c + 1), (q ^ 2) ^ i :=
  sum_divSq_prime_pow_const_filter_Ioc hq

/-- sum_divSq_le_sum_divisors_sq_arm1Only_Ioc. -/
theorem sum_divSq_le_sum_divisors_sq_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 2 :=
  sum_divSq_le_sum_divisors_sq_filter_Ioc

/-- sum_divSq_prime_arm1Only_Ioc. -/
theorem sum_divSq_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2 :=
  sum_divSq_prime_filter_Ioc h

/-- card_le_sum_divSq_arm1Only_Ioc. -/
theorem card_le_sum_divSq_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  card_le_sum_divSq_filter_Ioc h

/-- sum_divSq_le_card_mul_arm1Only_Ioc. -/
theorem sum_divSq_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divSq_le_card_mul_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_arm1Only_Ioc. -/
theorem three_mul_sum_divSq_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    3 * (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ (f L)), d ^ 2) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (4 ^ (f L + 1) - 1) :=
  three_mul_sum_divSq_two_pow_filter_Ioc

/-- sum_weight_sq_le_sum_divSq_arm1Only_Ioc. -/
theorem sum_weight_sq_le_sum_divSq_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  sum_weight_sq_le_sum_divSq_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_const_arm1Only_Ioc. -/
theorem three_mul_sum_divSq_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    3 * (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (4 ^ (c + 1) - 1) :=
  three_mul_sum_divSq_two_pow_const_filter_Ioc

/-- sum_divSq_eq_zero_arm1Only_Ioc. -/
theorem sum_divSq_eq_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = 0 :=
  sum_divSq_eq_zero_filter_Ioc h

/-- sum_divSq_prime_pow_const_arm1Only_Ioc. -/
theorem sum_divSq_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (q ^ c), d ^ 2) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (c + 1), (q ^ 2) ^ i :=
  sum_divSq_prime_pow_const_filter_Ioc hq

/-- sum_divSq_le_sum_divisors_sq_arm2Only_Ioc. -/
theorem sum_divSq_le_sum_divisors_sq_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 2 :=
  sum_divSq_le_sum_divisors_sq_filter_Ioc

/-- sum_divSq_prime_arm2Only_Ioc. -/
theorem sum_divSq_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2 :=
  sum_divSq_prime_filter_Ioc h

/-- card_le_sum_divSq_arm2Only_Ioc. -/
theorem card_le_sum_divSq_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  card_le_sum_divSq_filter_Ioc h

/-- sum_divSq_le_card_mul_arm2Only_Ioc. -/
theorem sum_divSq_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divSq_le_card_mul_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_arm2Only_Ioc. -/
theorem three_mul_sum_divSq_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    3 * (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ (f L)), d ^ 2) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (4 ^ (f L + 1) - 1) :=
  three_mul_sum_divSq_two_pow_filter_Ioc

/-- sum_weight_sq_le_sum_divSq_arm2Only_Ioc. -/
theorem sum_weight_sq_le_sum_divSq_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L) ^ 2) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2) :=
  sum_weight_sq_le_sum_divSq_filter_Ioc h

/-- three_mul_sum_divSq_two_pow_const_arm2Only_Ioc. -/
theorem three_mul_sum_divSq_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    3 * (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (2 ^ c), d ^ 2) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (4 ^ (c + 1) - 1) :=
  three_mul_sum_divSq_two_pow_const_filter_Ioc

/-- sum_divSq_eq_zero_arm2Only_Ioc. -/
theorem sum_divSq_eq_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d ^ 2)) = 0 :=
  sum_divSq_eq_zero_filter_Ioc h

/-- sum_divSq_prime_pow_const_arm2Only_Ioc. -/
theorem sum_divSq_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ∑ d ∈ Nat.divisors (q ^ c), d ^ 2) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * ∑ i ∈ Finset.range (c + 1), (q ^ 2) ^ i :=
  sum_divSq_prime_pow_const_filter_Ioc hq


end B17SlopeTests

#print axioms B17SlopeTests.sum_divSq_le_sum_divisors_sq_filter_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_divSq_filter_Ioc

#print axioms B17SlopeTests.sum_divSq_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_weight_sq_le_sum_divSq_filter_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divSq_eq_zero_filter_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divSq_le_sum_divisors_sq_arm1_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_divSq_arm1_Ioc

#print axioms B17SlopeTests.sum_divSq_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_weight_sq_le_sum_divSq_arm1_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divSq_eq_zero_arm1_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divSq_le_sum_divisors_sq_arm2_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_divSq_arm2_Ioc

#print axioms B17SlopeTests.sum_divSq_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_weight_sq_le_sum_divSq_arm2_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divSq_eq_zero_arm2_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divSq_le_sum_divisors_sq_either_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_divSq_either_Ioc

#print axioms B17SlopeTests.sum_divSq_le_card_mul_either_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_weight_sq_le_sum_divSq_either_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divSq_eq_zero_either_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divSq_le_sum_divisors_sq_both_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_divSq_both_Ioc

#print axioms B17SlopeTests.sum_divSq_le_card_mul_both_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_weight_sq_le_sum_divSq_both_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divSq_eq_zero_both_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divSq_le_sum_divisors_sq_neither_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_divSq_neither_Ioc

#print axioms B17SlopeTests.sum_divSq_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_weight_sq_le_sum_divSq_neither_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divSq_eq_zero_neither_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divSq_le_sum_divisors_sq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_divSq_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divSq_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_weight_sq_le_sum_divSq_exactlyOne_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divSq_eq_zero_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divSq_le_sum_divisors_sq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divSq_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divSq_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_weight_sq_le_sum_divSq_arm1Only_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divSq_eq_zero_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divSq_le_sum_divisors_sq_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divSq_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divSq_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_weight_sq_le_sum_divSq_arm2Only_Ioc

#print axioms B17SlopeTests.three_mul_sum_divSq_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divSq_eq_zero_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divSq_prime_pow_const_arm2Only_Ioc
