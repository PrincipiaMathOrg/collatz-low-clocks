import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumDivisorCountTwoHundredSeventeenths

/-!
# B17 slope tests: divisor-count-two-hundred-eighteenth-power sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered many arithmetic
functions of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the divisor-count-two-hundred-eighteenth-power
identities: divisor-count two-hundred-seventeenth power below its two-hundred-eighteenth power, prime weights
recover four hundred twenty-one vigintillion two hundred forty-nine novemdecillion one hundred sixty-six octodecillion six hundred seventy-four septendecillion two hundred twenty-eight sexdecillion seven hundred forty-six quindecillion seven hundred ninety-one quattuordecillion six hundred seventy-two tredecillion one hundred ten duodecillion seven hundred thirty-four undecillion six hundred eighty-one decillion seven hundred twenty-nine nonillion two hundred seventy-five octillion five hundred eighty septillion three hundred eighty-one sextillion six hundred two quintillion one hundred ninety-six quadrillion four hundred forty-five trillion seventeen billion two hundred forty-three million nine hundred ten thousand one hundred forty-four times the cardinality, cardinality below the sum
for positive weights, the cardinality-times-bound estimate,
exact recovery on powers of two, domination by the two-hundred-eighteenth power of the
divisor sum, constant powers of two, vanishing on zero
weights, and constant prime powers.  Weights `f` are
arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem divCardTwoHundredEighteenth_prime_eq {p : ℕ} (hp : p.Prime) :
    (Nat.divisors p).card ^ 218 = 421249166674228746791672110734681729275580381602196445017243910144 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  norm_num


private theorem one_le_divCardTwoHundredEighteenth {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (Nat.divisors n).card ^ 218 := by
  have h1 : 1 ∈ Nat.divisors n :=
    Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hcard : 1 ≤ (Nat.divisors n).card :=
    Finset.card_pos.mpr ⟨1, h1⟩
  calc 1 = 1 ^ 218 := by norm_num
  _ ≤ (Nat.divisors n).card ^ 218 :=
      Nat.pow_le_pow_left hcard 218

private theorem divCardTwoHundredEighteenth_prime_pow_eq {q c : ℕ}
    (hq : q.Prime) :
    (Nat.divisors (q ^ c)).card ^ 218 = (c + 1) ^ 218 := by
  rw [Nat.divisors_prime_pow hq, Finset.card_map,
    Finset.card_range]

private theorem divCardTwoHundredEighteenth_le_divisors_two_hundred_eighteenth (n : ℕ) :
    (Nat.divisors n).card ^ 218 ≤
      (∑ d ∈ Nat.divisors n, d) ^ 218 := by
  apply Nat.pow_le_pow_left _ 218
  have h : (Nat.divisors n).card =
      ∑ _d ∈ Nat.divisors n, 1 := by simp
  rw [h]
  exact Finset.sum_le_sum fun d hd =>
    Nat.pos_of_mem_divisors hd

private theorem divCardTwoHundredEighteenth_zero_eq :
    (Nat.divisors 0).card ^ 218 = 0 := by
  rw [Nat.divisors_zero]; simp

/-- Generic: divisor-count-two-hundred-seventeenth-power sum below divisor-count-two-hundred-eighteenth-power
sum over a phase. -/
theorem sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 217) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 218 :=
  Finset.sum_le_sum fun L _ => by
    by_cases hx : (Nat.divisors (f L)).card = 0
    · rw [hx]; norm_num
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hx) (by norm_num)

/-- Generic: prime weights recover four hundred twenty-one vigintillion two hundred forty-nine novemdecillion one hundred sixty-six octodecillion six hundred seventy-four septendecillion two hundred twenty-eight sexdecillion seven hundred forty-six quindecillion seven hundred ninety-one quattuordecillion six hundred seventy-two tredecillion one hundred ten duodecillion seven hundred thirty-four undecillion six hundred eighty-one decillion seven hundred twenty-nine nonillion two hundred seventy-five octillion five hundred eighty septillion three hundred eighty-one sextillion six hundred two quintillion one hundred ninety-six quadrillion four hundred forty-five trillion seventeen billion two hundred forty-three million nine hundred ten thousand one hundred forty-four times the
cardinality under divisor-count-two-hundred-eighteenth-power sum over a phase. -/
theorem sum_divCardTwoHundredEighteenth_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 218) =
      421249166674228746791672110734681729275580381602196445017243910144 * (Finset.filter p (Finset.Ioc J K)).card := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard, Finset.mul_sum]
  exact Finset.sum_congr rfl fun L hL => by
    rw [divCardTwoHundredEighteenth_prime_eq (h L hL)]; norm_num

/-- Generic: cardinality at most divisor-count-two-hundred-eighteenth-power sum
for positive weights over a phase. -/
theorem card_le_sum_divCardTwoHundredEighteenth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 218 := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    one_le_divCardTwoHundredEighteenth (h L hL)

/-- Generic: divisor-count-two-hundred-eighteenth-power sum at most cardinality
times a bound over a phase. -/
theorem sum_divCardTwoHundredEighteenth_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (Nat.divisors (f L)).card ^ 218 ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 218) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc _ ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum h
  _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: divisor-count-two-hundred-eighteenth-power sum on powers of two
over a phase. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ (f L))).card ^ 218) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L + 1) ^ 218 :=
  Finset.sum_congr rfl fun L _ =>
    divCardTwoHundredEighteenth_prime_pow_eq Nat.prime_two

/-- Generic: divisor-count-two-hundred-eighteenth-power sum dominated by two-hundred-eighteenth power of
divisor sum over a phase. -/
theorem sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 218) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (∑ d ∈ Nat.divisors (f L), d) ^ 218 :=
  Finset.sum_le_sum fun L _ =>
    divCardTwoHundredEighteenth_le_divisors_two_hundred_eighteenth (f L)

/-- Generic: constant power of two divisor-count-two-hundred-eighteenth-power
sum over a phase. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ c)).card ^ 218) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 218 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredEighteenth_prime_pow_eq Nat.prime_two]

/-- Generic: divisor-count-two-hundred-eighteenth-power sum vanishes on zero
weights over a phase. -/
theorem sum_divCardTwoHundredEighteenth_eq_zero_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L = 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 218) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  rw [h L hL]
  exact divCardTwoHundredEighteenth_zero_eq

/-- Generic: constant prime power divisor-count-two-hundred-eighteenth-power
sum over a phase. -/
theorem sum_divCardTwoHundredEighteenth_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (q ^ c)).card ^ 218) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 218 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredEighteenth_prime_pow_eq hq]

/-- sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm1_Ioc. -/
theorem sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 217) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_prime_arm1_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 421249166674228746791672110734681729275580381602196445017243910144 * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredEighteenth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredEighteenth_arm1_Ioc. -/
theorem card_le_sum_divCardTwoHundredEighteenth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  card_le_sum_divCardTwoHundredEighteenth_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_le_card_mul_arm1_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredEighteenth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_two_pow_arm1_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 218) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm1_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 218 :=
  sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_two_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 218) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_eq_zero_arm1_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_eq_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 0 :=
  sum_divCardTwoHundredEighteenth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_prime_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 218) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm2_Ioc. -/
theorem sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 217) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_prime_arm2_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 421249166674228746791672110734681729275580381602196445017243910144 * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredEighteenth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredEighteenth_arm2_Ioc. -/
theorem card_le_sum_divCardTwoHundredEighteenth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  card_le_sum_divCardTwoHundredEighteenth_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_le_card_mul_arm2_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredEighteenth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_two_pow_arm2_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 218) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm2_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 218 :=
  sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_two_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 218) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_eq_zero_arm2_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_eq_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 0 :=
  sum_divCardTwoHundredEighteenth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_prime_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 218) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_either_Ioc. -/
theorem sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 217) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_prime_either_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 421249166674228746791672110734681729275580381602196445017243910144 * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredEighteenth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredEighteenth_either_Ioc. -/
theorem card_le_sum_divCardTwoHundredEighteenth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  card_le_sum_divCardTwoHundredEighteenth_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_le_card_mul_either_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredEighteenth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_two_pow_either_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 218) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_either_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 218 :=
  sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_two_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 218) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_eq_zero_either_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_eq_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 0 :=
  sum_divCardTwoHundredEighteenth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_prime_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 218) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_both_Ioc. -/
theorem sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 217) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_prime_both_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 421249166674228746791672110734681729275580381602196445017243910144 * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredEighteenth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredEighteenth_both_Ioc. -/
theorem card_le_sum_divCardTwoHundredEighteenth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  card_le_sum_divCardTwoHundredEighteenth_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_le_card_mul_both_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredEighteenth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_two_pow_both_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 218) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_both_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 218 :=
  sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_two_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 218) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_eq_zero_both_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_eq_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 0 :=
  sum_divCardTwoHundredEighteenth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_prime_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 218) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_neither_Ioc. -/
theorem sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 217) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_prime_neither_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 421249166674228746791672110734681729275580381602196445017243910144 * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredEighteenth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredEighteenth_neither_Ioc. -/
theorem card_le_sum_divCardTwoHundredEighteenth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  card_le_sum_divCardTwoHundredEighteenth_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_le_card_mul_neither_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredEighteenth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_two_pow_neither_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 218) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_neither_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 218 :=
  sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_two_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 218) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_eq_zero_neither_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_eq_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 0 :=
  sum_divCardTwoHundredEighteenth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_prime_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 218) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 217) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_prime_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 421249166674228746791672110734681729275580381602196445017243910144 * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredEighteenth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredEighteenth_exactlyOne_Ioc. -/
theorem card_le_sum_divCardTwoHundredEighteenth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  card_le_sum_divCardTwoHundredEighteenth_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_le_card_mul_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredEighteenth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_two_pow_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 218) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 218 :=
  sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_two_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 218) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_eq_zero_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_eq_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 0 :=
  sum_divCardTwoHundredEighteenth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 218) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 217) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_prime_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 421249166674228746791672110734681729275580381602196445017243910144 * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredEighteenth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredEighteenth_arm1Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredEighteenth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  card_le_sum_divCardTwoHundredEighteenth_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_le_card_mul_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredEighteenth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_two_pow_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 218) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 218 :=
  sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_two_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 218) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_eq_zero_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_eq_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 0 :=
  sum_divCardTwoHundredEighteenth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_prime_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 218) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 217) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_prime_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 421249166674228746791672110734681729275580381602196445017243910144 * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredEighteenth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredEighteenth_arm2Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredEighteenth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 :=
  card_le_sum_divCardTwoHundredEighteenth_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_le_card_mul_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredEighteenth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_two_pow_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 218) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 218 :=
  sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_two_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 218) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredEighteenth_eq_zero_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_eq_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 218) = 0 :=
  sum_divCardTwoHundredEighteenth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredEighteenth_prime_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredEighteenth_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 218) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 218 :=
  sum_divCardTwoHundredEighteenth_prime_pow_const_filter_Ioc hq


end B17SlopeTests

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredEighteenth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_eq_zero_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredEighteenth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_eq_zero_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredEighteenth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_eq_zero_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredEighteenth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_eq_zero_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredEighteenth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_eq_zero_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredEighteenth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_eq_zero_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredEighteenth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_eq_zero_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredEighteenth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_eq_zero_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventeenth_le_sum_divCardTwoHundredEighteenth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredEighteenth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_le_sum_divisors_two_hundred_eighteenth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_eq_zero_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredEighteenth_prime_pow_const_arm2Only_Ioc
