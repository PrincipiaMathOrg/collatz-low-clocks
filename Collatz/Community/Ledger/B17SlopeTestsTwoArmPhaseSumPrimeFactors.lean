import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumSize

/-!
# B17 slope tests: distinct-prime-factor sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial, Fibonacci, division/modulus, gcd/lcm, totient,
divisor-sum, Möbius, square-root, base-two logarithm and
bit-length algebra of arbitrary nonnegative weights over each
arm phase in a horizon window.  Here are the
distinct-prime-factor (`Nat.primeFactors.card`) identities:
domination by the weight sum, exact recovery on prime weights
and on powers of two, positivity above one, the
cardinality-times-bound estimate, invariance under positive
powers, additivity on coprime products, constant prime powers,
and subadditivity on products.  Weights `f` are arbitrary;
this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem card_primeFactors_le_self (n : ℕ) :
    n.primeFactors.card ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsub : n.primeFactors ⊆ Finset.Ioc 1 n := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      obtain ⟨hprime, hdvd, -⟩ := hp
      simp only [Finset.mem_Ioc]
      exact ⟨hprime.one_lt, Nat.le_of_dvd hn hdvd⟩
    calc n.primeFactors.card
        ≤ (Finset.Ioc 1 n).card := Finset.card_le_card hsub
      _ ≤ n := by simp

/-- Generic: distinct-prime-factor sum over a phase is at
most the weight sum. -/
theorem sum_card_primeFactors_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactors.card) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum fun L _ => card_primeFactors_le_self (f L)

/-- Generic: prime weights recover the cardinality under
distinct-prime-factor count over a phase. -/
theorem sum_card_primeFactors_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactors.card) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro L hL
  rw [(h L hL).primeFactors]
  simp

/-- Generic: positive powers of two recover the cardinality
under distinct-prime-factor count over a phase. -/
theorem sum_card_primeFactors_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (2 ^ (f L)).primeFactors.card) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro L hL
  have hf : f L ≠ 0 := by have := h L hL; omega
  rw [Nat.primeFactors_prime_pow hf Nat.prime_two]
  simp

/-- Generic: weights above one have distinct-prime-factor
sum at least the cardinality over a phase. -/
theorem card_le_sum_card_primeFactors_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      2 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactors.card := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro L hL
  have h2 := h L hL
  obtain ⟨q, hq, hdvd⟩ :=
    Nat.exists_prime_and_dvd (show f L ≠ 1 by omega)
  have hmem : q ∈ (f L).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hdvd, by omega⟩
  exact Finset.card_pos.mpr ⟨q, hmem⟩

/-- Generic: distinct-prime-factor sum over a phase is at
most cardinality times a bound. -/
theorem sum_card_primeFactors_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactors.card) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (f L).primeFactors.card)
      ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum fun L hL =>
          le_trans (card_primeFactors_le_self (f L)) (h L hL)
    _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: positive powers do not change the
distinct-prime-factor sum over a phase. -/
theorem sum_card_primeFactors_pow_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ}
    (hc : 1 ≤ c) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ((f L) ^ c).primeFactors.card) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L).primeFactors.card := by
  apply Finset.sum_congr rfl
  intro L _
  rw [Nat.primeFactors_pow _ (show c ≠ 0 by omega)]

/-- Generic: distinct-prime-factor count is additive on
coprime products over a phase. -/
theorem sum_card_primeFactors_mul_coprime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      Nat.Coprime (f L) (g L) ∧ f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ((f L) * (g L)).primeFactors.card) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (f L).primeFactors.card) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (g L).primeFactors.card := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L hL
  obtain ⟨hcop, hf, hg⟩ := h L hL
  rw [Nat.primeFactors_mul hf hg]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rw [Nat.mem_primeFactors] at hq1 hq2
  have hdvd : q ∣ Nat.gcd (f L) (g L) :=
    Nat.dvd_gcd hq1.2.1 hq2.2.1
  rw [hcop] at hdvd
  exact hq1.1.not_dvd_one hdvd

/-- Generic: a constant positive prime power recovers the
cardinality under distinct-prime-factor count over a
phase. -/
theorem sum_card_primeFactors_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ}
    (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (q ^ c).primeFactors.card) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  rw [Nat.primeFactors_prime_pow (show c ≠ 0 by omega) hq]
  simp

/-- Generic: distinct-prime-factor count is subadditive on
products over a phase. -/
theorem sum_card_primeFactors_mul_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        ((f L) * (g L)).primeFactors.card) ≤
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (f L).primeFactors.card) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          (g L).primeFactors.card := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro L hL
  obtain ⟨hf, hg⟩ := h L hL
  rw [Nat.primeFactors_mul hf hg]
  exact Finset.card_union_le _ _


/-- sum_card_primeFactors_le_arm1_Ioc. -/
theorem sum_card_primeFactors_le_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_card_primeFactors_le_filter_Ioc

/-- sum_card_primeFactors_prime_arm1_Ioc. -/
theorem sum_card_primeFactors_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_filter_Ioc h

/-- sum_card_primeFactors_two_pow_arm1_Ioc. -/
theorem sum_card_primeFactors_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactors.card) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_two_pow_filter_Ioc h

/-- card_le_sum_card_primeFactors_arm1_Ioc. -/
theorem card_le_sum_card_primeFactors_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  card_le_sum_card_primeFactors_filter_Ioc h

/-- sum_card_primeFactors_le_card_mul_arm1_Ioc. -/
theorem sum_card_primeFactors_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_card_primeFactors_le_card_mul_filter_Ioc h

/-- sum_card_primeFactors_pow_arm1_Ioc. -/
theorem sum_card_primeFactors_pow_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 1 ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactors.card) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  sum_card_primeFactors_pow_filter_Ioc hc

/-- sum_card_primeFactors_mul_coprime_arm1_Ioc. -/
theorem sum_card_primeFactors_mul_coprime_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L) ∧ f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_coprime_filter_Ioc h

/-- sum_card_primeFactors_prime_pow_const_arm1_Ioc. -/
theorem sum_card_primeFactors_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactors.card) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_pow_const_filter_Ioc hq hc

/-- sum_card_primeFactors_mul_le_arm1_Ioc. -/
theorem sum_card_primeFactors_mul_le_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_le_filter_Ioc h

/-- sum_card_primeFactors_le_arm2_Ioc. -/
theorem sum_card_primeFactors_le_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_card_primeFactors_le_filter_Ioc

/-- sum_card_primeFactors_prime_arm2_Ioc. -/
theorem sum_card_primeFactors_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_filter_Ioc h

/-- sum_card_primeFactors_two_pow_arm2_Ioc. -/
theorem sum_card_primeFactors_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactors.card) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_two_pow_filter_Ioc h

/-- card_le_sum_card_primeFactors_arm2_Ioc. -/
theorem card_le_sum_card_primeFactors_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  card_le_sum_card_primeFactors_filter_Ioc h

/-- sum_card_primeFactors_le_card_mul_arm2_Ioc. -/
theorem sum_card_primeFactors_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_card_primeFactors_le_card_mul_filter_Ioc h

/-- sum_card_primeFactors_pow_arm2_Ioc. -/
theorem sum_card_primeFactors_pow_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 1 ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactors.card) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  sum_card_primeFactors_pow_filter_Ioc hc

/-- sum_card_primeFactors_mul_coprime_arm2_Ioc. -/
theorem sum_card_primeFactors_mul_coprime_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L) ∧ f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_coprime_filter_Ioc h

/-- sum_card_primeFactors_prime_pow_const_arm2_Ioc. -/
theorem sum_card_primeFactors_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactors.card) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_pow_const_filter_Ioc hq hc

/-- sum_card_primeFactors_mul_le_arm2_Ioc. -/
theorem sum_card_primeFactors_mul_le_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_le_filter_Ioc h

/-- sum_card_primeFactors_le_either_Ioc. -/
theorem sum_card_primeFactors_le_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_card_primeFactors_le_filter_Ioc

/-- sum_card_primeFactors_prime_either_Ioc. -/
theorem sum_card_primeFactors_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_filter_Ioc h

/-- sum_card_primeFactors_two_pow_either_Ioc. -/
theorem sum_card_primeFactors_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactors.card) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_two_pow_filter_Ioc h

/-- card_le_sum_card_primeFactors_either_Ioc. -/
theorem card_le_sum_card_primeFactors_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  card_le_sum_card_primeFactors_filter_Ioc h

/-- sum_card_primeFactors_le_card_mul_either_Ioc. -/
theorem sum_card_primeFactors_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_card_primeFactors_le_card_mul_filter_Ioc h

/-- sum_card_primeFactors_pow_either_Ioc. -/
theorem sum_card_primeFactors_pow_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 1 ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactors.card) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  sum_card_primeFactors_pow_filter_Ioc hc

/-- sum_card_primeFactors_mul_coprime_either_Ioc. -/
theorem sum_card_primeFactors_mul_coprime_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L) ∧ f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_coprime_filter_Ioc h

/-- sum_card_primeFactors_prime_pow_const_either_Ioc. -/
theorem sum_card_primeFactors_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactors.card) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_pow_const_filter_Ioc hq hc

/-- sum_card_primeFactors_mul_le_either_Ioc. -/
theorem sum_card_primeFactors_mul_le_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_le_filter_Ioc h

/-- sum_card_primeFactors_le_both_Ioc. -/
theorem sum_card_primeFactors_le_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_card_primeFactors_le_filter_Ioc

/-- sum_card_primeFactors_prime_both_Ioc. -/
theorem sum_card_primeFactors_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_filter_Ioc h

/-- sum_card_primeFactors_two_pow_both_Ioc. -/
theorem sum_card_primeFactors_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactors.card) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_two_pow_filter_Ioc h

/-- card_le_sum_card_primeFactors_both_Ioc. -/
theorem card_le_sum_card_primeFactors_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  card_le_sum_card_primeFactors_filter_Ioc h

/-- sum_card_primeFactors_le_card_mul_both_Ioc. -/
theorem sum_card_primeFactors_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_card_primeFactors_le_card_mul_filter_Ioc h

/-- sum_card_primeFactors_pow_both_Ioc. -/
theorem sum_card_primeFactors_pow_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 1 ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactors.card) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  sum_card_primeFactors_pow_filter_Ioc hc

/-- sum_card_primeFactors_mul_coprime_both_Ioc. -/
theorem sum_card_primeFactors_mul_coprime_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L) ∧ f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_coprime_filter_Ioc h

/-- sum_card_primeFactors_prime_pow_const_both_Ioc. -/
theorem sum_card_primeFactors_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactors.card) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_pow_const_filter_Ioc hq hc

/-- sum_card_primeFactors_mul_le_both_Ioc. -/
theorem sum_card_primeFactors_mul_le_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_le_filter_Ioc h

/-- sum_card_primeFactors_le_neither_Ioc. -/
theorem sum_card_primeFactors_le_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_card_primeFactors_le_filter_Ioc

/-- sum_card_primeFactors_prime_neither_Ioc. -/
theorem sum_card_primeFactors_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_filter_Ioc h

/-- sum_card_primeFactors_two_pow_neither_Ioc. -/
theorem sum_card_primeFactors_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactors.card) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_two_pow_filter_Ioc h

/-- card_le_sum_card_primeFactors_neither_Ioc. -/
theorem card_le_sum_card_primeFactors_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  card_le_sum_card_primeFactors_filter_Ioc h

/-- sum_card_primeFactors_le_card_mul_neither_Ioc. -/
theorem sum_card_primeFactors_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_card_primeFactors_le_card_mul_filter_Ioc h

/-- sum_card_primeFactors_pow_neither_Ioc. -/
theorem sum_card_primeFactors_pow_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 1 ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactors.card) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  sum_card_primeFactors_pow_filter_Ioc hc

/-- sum_card_primeFactors_mul_coprime_neither_Ioc. -/
theorem sum_card_primeFactors_mul_coprime_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L) ∧ f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_coprime_filter_Ioc h

/-- sum_card_primeFactors_prime_pow_const_neither_Ioc. -/
theorem sum_card_primeFactors_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactors.card) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_pow_const_filter_Ioc hq hc

/-- sum_card_primeFactors_mul_le_neither_Ioc. -/
theorem sum_card_primeFactors_mul_le_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_le_filter_Ioc h

/-- sum_card_primeFactors_le_exactlyOne_Ioc. -/
theorem sum_card_primeFactors_le_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_card_primeFactors_le_filter_Ioc

/-- sum_card_primeFactors_prime_exactlyOne_Ioc. -/
theorem sum_card_primeFactors_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_filter_Ioc h

/-- sum_card_primeFactors_two_pow_exactlyOne_Ioc. -/
theorem sum_card_primeFactors_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactors.card) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_two_pow_filter_Ioc h

/-- card_le_sum_card_primeFactors_exactlyOne_Ioc. -/
theorem card_le_sum_card_primeFactors_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  card_le_sum_card_primeFactors_filter_Ioc h

/-- sum_card_primeFactors_le_card_mul_exactlyOne_Ioc. -/
theorem sum_card_primeFactors_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_card_primeFactors_le_card_mul_filter_Ioc h

/-- sum_card_primeFactors_pow_exactlyOne_Ioc. -/
theorem sum_card_primeFactors_pow_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 1 ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactors.card) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  sum_card_primeFactors_pow_filter_Ioc hc

/-- sum_card_primeFactors_mul_coprime_exactlyOne_Ioc. -/
theorem sum_card_primeFactors_mul_coprime_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L) ∧ f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_coprime_filter_Ioc h

/-- sum_card_primeFactors_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_card_primeFactors_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactors.card) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_pow_const_filter_Ioc hq hc

/-- sum_card_primeFactors_mul_le_exactlyOne_Ioc. -/
theorem sum_card_primeFactors_mul_le_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_le_filter_Ioc h

/-- sum_card_primeFactors_le_arm1Only_Ioc. -/
theorem sum_card_primeFactors_le_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_card_primeFactors_le_filter_Ioc

/-- sum_card_primeFactors_prime_arm1Only_Ioc. -/
theorem sum_card_primeFactors_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_filter_Ioc h

/-- sum_card_primeFactors_two_pow_arm1Only_Ioc. -/
theorem sum_card_primeFactors_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactors.card) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_two_pow_filter_Ioc h

/-- card_le_sum_card_primeFactors_arm1Only_Ioc. -/
theorem card_le_sum_card_primeFactors_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  card_le_sum_card_primeFactors_filter_Ioc h

/-- sum_card_primeFactors_le_card_mul_arm1Only_Ioc. -/
theorem sum_card_primeFactors_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_card_primeFactors_le_card_mul_filter_Ioc h

/-- sum_card_primeFactors_pow_arm1Only_Ioc. -/
theorem sum_card_primeFactors_pow_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 1 ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactors.card) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  sum_card_primeFactors_pow_filter_Ioc hc

/-- sum_card_primeFactors_mul_coprime_arm1Only_Ioc. -/
theorem sum_card_primeFactors_mul_coprime_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L) ∧ f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_coprime_filter_Ioc h

/-- sum_card_primeFactors_prime_pow_const_arm1Only_Ioc. -/
theorem sum_card_primeFactors_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactors.card) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_pow_const_filter_Ioc hq hc

/-- sum_card_primeFactors_mul_le_arm1Only_Ioc. -/
theorem sum_card_primeFactors_mul_le_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_le_filter_Ioc h

/-- sum_card_primeFactors_le_arm2Only_Ioc. -/
theorem sum_card_primeFactors_le_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_card_primeFactors_le_filter_Ioc

/-- sum_card_primeFactors_prime_arm2Only_Ioc. -/
theorem sum_card_primeFactors_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Prime (f L)) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_filter_Ioc h

/-- sum_card_primeFactors_two_pow_arm2Only_Ioc. -/
theorem sum_card_primeFactors_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (2 ^ (f L)).primeFactors.card) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_two_pow_filter_Ioc h

/-- card_le_sum_card_primeFactors_arm2Only_Ioc. -/
theorem card_le_sum_card_primeFactors_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  card_le_sum_card_primeFactors_filter_Ioc h

/-- sum_card_primeFactors_le_card_mul_arm2Only_Ioc. -/
theorem sum_card_primeFactors_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_card_primeFactors_le_card_mul_filter_Ioc h

/-- sum_card_primeFactors_pow_arm2Only_Ioc. -/
theorem sum_card_primeFactors_pow_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 1 ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) ^ c).primeFactors.card) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card :=
  sum_card_primeFactors_pow_filter_Ioc hc

/-- sum_card_primeFactors_mul_coprime_arm2Only_Ioc. -/
theorem sum_card_primeFactors_mul_coprime_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.Coprime (f L) (g L) ∧ f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_coprime_filter_Ioc h

/-- sum_card_primeFactors_prime_pow_const_arm2Only_Ioc. -/
theorem sum_card_primeFactors_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : Nat.Prime q) (hc : 1 ≤ c) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (q ^ c).primeFactors.card) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_primeFactors_prime_pow_const_filter_Ioc hq hc

/-- sum_card_primeFactors_mul_le_arm2Only_Ioc. -/
theorem sum_card_primeFactors_mul_le_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≠ 0 ∧ g L ≠ 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), ((f L) * (g L)).primeFactors.card) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).primeFactors.card) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (g L).primeFactors.card :=
  sum_card_primeFactors_mul_le_filter_Ioc h


end B17SlopeTests

#print axioms B17SlopeTests.sum_card_primeFactors_le_filter_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_filter_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_two_pow_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_card_primeFactors_filter_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_pow_filter_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_coprime_filter_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_le_filter_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_arm1_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_arm1_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_two_pow_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_card_primeFactors_arm1_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_coprime_arm1_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_le_arm1_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_arm2_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_arm2_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_two_pow_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_card_primeFactors_arm2_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_coprime_arm2_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_le_arm2_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_either_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_either_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_two_pow_either_Ioc

#print axioms B17SlopeTests.card_le_sum_card_primeFactors_either_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_pow_either_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_coprime_either_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_le_either_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_both_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_both_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_two_pow_both_Ioc

#print axioms B17SlopeTests.card_le_sum_card_primeFactors_both_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_pow_both_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_coprime_both_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_le_both_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_neither_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_neither_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_two_pow_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_card_primeFactors_neither_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_pow_neither_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_coprime_neither_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_le_neither_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_card_primeFactors_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_coprime_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_arm1Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_card_primeFactors_arm1Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_coprime_arm1Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_arm2Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_card_primeFactors_arm2Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_coprime_arm2Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_prime_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_card_primeFactors_mul_le_arm2Only_Ioc
