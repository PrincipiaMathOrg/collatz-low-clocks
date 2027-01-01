import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumDivisorCountTwoHundredFiftySixths

/-!
# B17 slope tests: divisor-count-two-hundred-fifty-seventh-power sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered many arithmetic
functions of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the divisor-count-two-hundred-fifty-seventh-power
identities: divisor-count two-hundred-fifty-sixth power below its two-hundred-fifty-seventh power, prime weights
recover two hundred thirty-one quattuorvigintillion five hundred eighty-four trevigintillion one hundred seventy-eight duovigintillion four hundred seventy-four unvigintillion six hundred thirty-two vigintillion three hundred ninety novemdecillion eight hundred forty-seven octodecillion one hundred forty-one septendecillion nine hundred seventy sexdecillion seventeen quindecillion three hundred seventy-five quattuordecillion eight hundred fifteen tredecillion seven hundred six duodecillion five hundred thirty-nine undecillion nine hundred sixty-nine decillion three hundred thirty-one nonillion two hundred eighty-one octillion one hundred twenty-eight septillion seventy-eight sextillion nine hundred fifteen quintillion one hundred sixty-eight quadrillion fifteen trillion eight hundred twenty-six billion two hundred fifty-nine million two hundred seventy-nine thousand eight hundred seventy-two times the cardinality, cardinality below the sum
for positive weights, the cardinality-times-bound estimate,
exact recovery on powers of two, domination by the two-hundred-fifty-seventh power of the
divisor sum, constant powers of two, vanishing on zero
weights, and constant prime powers.  Weights `f` are
arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

set_option exponentiation.threshold 512

namespace B17SlopeTests

open scoped Classical

private theorem divCardTwoHundredFiftySeventh_prime_eq {p : ℕ} (hp : p.Prime) :
    (Nat.divisors p).card ^ 257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  norm_num


private theorem one_le_divCardTwoHundredFiftySeventh {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (Nat.divisors n).card ^ 257 := by
  have h1 : 1 ∈ Nat.divisors n :=
    Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hcard : 1 ≤ (Nat.divisors n).card :=
    Finset.card_pos.mpr ⟨1, h1⟩
  calc 1 = 1 ^ 257 := by norm_num
  _ ≤ (Nat.divisors n).card ^ 257 :=
      Nat.pow_le_pow_left hcard 257

private theorem divCardTwoHundredFiftySeventh_prime_pow_eq {q c : ℕ}
    (hq : q.Prime) :
    (Nat.divisors (q ^ c)).card ^ 257 = (c + 1) ^ 257 := by
  rw [Nat.divisors_prime_pow hq, Finset.card_map,
    Finset.card_range]

private theorem divCardTwoHundredFiftySeventh_le_divisors_two_hundred_fifty_seventh (n : ℕ) :
    (Nat.divisors n).card ^ 257 ≤
      (∑ d ∈ Nat.divisors n, d) ^ 257 := by
  apply Nat.pow_le_pow_left _ 257
  have h : (Nat.divisors n).card =
      ∑ _d ∈ Nat.divisors n, 1 := by simp
  rw [h]
  exact Finset.sum_le_sum fun d hd =>
    Nat.pos_of_mem_divisors hd

private theorem divCardTwoHundredFiftySeventh_zero_eq :
    (Nat.divisors 0).card ^ 257 = 0 := by
  rw [Nat.divisors_zero]; simp

/-- Generic: divisor-count-two-hundred-fifty-sixth-power sum below divisor-count-two-hundred-fifty-seventh-power
sum over a phase. -/
theorem sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 256) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 257 :=
  Finset.sum_le_sum fun L _ => by
    by_cases hx : (Nat.divisors (f L)).card = 0
    · rw [hx]; norm_num
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hx) (by norm_num)

/-- Generic: prime weights recover two hundred thirty-one quattuorvigintillion five hundred eighty-four trevigintillion one hundred seventy-eight duovigintillion four hundred seventy-four unvigintillion six hundred thirty-two vigintillion three hundred ninety novemdecillion eight hundred forty-seven octodecillion one hundred forty-one septendecillion nine hundred seventy sexdecillion seventeen quindecillion three hundred seventy-five quattuordecillion eight hundred fifteen tredecillion seven hundred six duodecillion five hundred thirty-nine undecillion nine hundred sixty-nine decillion three hundred thirty-one nonillion two hundred eighty-one octillion one hundred twenty-eight septillion seventy-eight sextillion nine hundred fifteen quintillion one hundred sixty-eight quadrillion fifteen trillion eight hundred twenty-six billion two hundred fifty-nine million two hundred seventy-nine thousand eight hundred seventy-two times the
cardinality under divisor-count-two-hundred-fifty-seventh-power sum over a phase. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 257) =
      231584178474632390847141970017375815706539969331281128078915168015826259279872 * (Finset.filter p (Finset.Ioc J K)).card := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard, Finset.mul_sum]
  exact Finset.sum_congr rfl fun L hL => by
    rw [divCardTwoHundredFiftySeventh_prime_eq (h L hL)]; norm_num

/-- Generic: cardinality at most divisor-count-two-hundred-fifty-seventh-power sum
for positive weights over a phase. -/
theorem card_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 257 := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    one_le_divCardTwoHundredFiftySeventh (h L hL)

/-- Generic: divisor-count-two-hundred-fifty-seventh-power sum at most cardinality
times a bound over a phase. -/
theorem sum_divCardTwoHundredFiftySeventh_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (Nat.divisors (f L)).card ^ 257 ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 257) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc _ ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum h
  _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: divisor-count-two-hundred-fifty-seventh-power sum on powers of two
over a phase. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ (f L))).card ^ 257) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L + 1) ^ 257 :=
  Finset.sum_congr rfl fun L _ =>
    divCardTwoHundredFiftySeventh_prime_pow_eq Nat.prime_two

/-- Generic: divisor-count-two-hundred-fifty-seventh-power sum dominated by two-hundred-fifty-seventh power of
divisor sum over a phase. -/
theorem sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 257) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (∑ d ∈ Nat.divisors (f L), d) ^ 257 :=
  Finset.sum_le_sum fun L _ =>
    divCardTwoHundredFiftySeventh_le_divisors_two_hundred_fifty_seventh (f L)

/-- Generic: constant power of two divisor-count-two-hundred-fifty-seventh-power
sum over a phase. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ c)).card ^ 257) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 257 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredFiftySeventh_prime_pow_eq Nat.prime_two]

/-- Generic: divisor-count-two-hundred-fifty-seventh-power sum vanishes on zero
weights over a phase. -/
theorem sum_divCardTwoHundredFiftySeventh_eq_zero_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L = 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 257) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  rw [h L hL]
  exact divCardTwoHundredFiftySeventh_zero_eq

/-- Generic: constant prime power divisor-count-two-hundred-fifty-seventh-power
sum over a phase. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (q ^ c)).card ^ 257) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 257 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredFiftySeventh_prime_pow_eq hq]

/-- sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 256) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_prime_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 231584178474632390847141970017375815706539969331281128078915168015826259279872 * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftySeventh_arm1_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftySeventh_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  card_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_le_card_mul_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_two_pow_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 257) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_two_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 257) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_eq_zero_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_eq_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 0 :=
  sum_divCardTwoHundredFiftySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 257) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 256) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_prime_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 231584178474632390847141970017375815706539969331281128078915168015826259279872 * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftySeventh_arm2_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftySeventh_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  card_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_le_card_mul_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_two_pow_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 257) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_two_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 257) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_eq_zero_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_eq_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 0 :=
  sum_divCardTwoHundredFiftySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 257) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_either_Ioc. -/
theorem sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 256) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_prime_either_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 231584178474632390847141970017375815706539969331281128078915168015826259279872 * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftySeventh_either_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftySeventh_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  card_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_le_card_mul_either_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_two_pow_either_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 257) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_either_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_two_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 257) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_eq_zero_either_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_eq_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 0 :=
  sum_divCardTwoHundredFiftySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_prime_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 257) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_both_Ioc. -/
theorem sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 256) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_prime_both_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 231584178474632390847141970017375815706539969331281128078915168015826259279872 * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftySeventh_both_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftySeventh_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  card_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_le_card_mul_both_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_two_pow_both_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 257) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_both_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_two_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 257) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_eq_zero_both_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_eq_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 0 :=
  sum_divCardTwoHundredFiftySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_prime_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 257) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 256) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_prime_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 231584178474632390847141970017375815706539969331281128078915168015826259279872 * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftySeventh_neither_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftySeventh_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  card_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_le_card_mul_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_two_pow_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 257) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_two_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 257) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_eq_zero_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_eq_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 0 :=
  sum_divCardTwoHundredFiftySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_prime_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 257) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 256) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_prime_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 231584178474632390847141970017375815706539969331281128078915168015826259279872 * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftySeventh_exactlyOne_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftySeventh_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  card_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_le_card_mul_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_two_pow_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 257) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_two_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 257) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_eq_zero_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_eq_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 0 :=
  sum_divCardTwoHundredFiftySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 257) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 256) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_prime_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 231584178474632390847141970017375815706539969331281128078915168015826259279872 * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftySeventh_arm1Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftySeventh_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  card_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_le_card_mul_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_two_pow_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 257) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_two_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 257) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_eq_zero_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_eq_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 0 :=
  sum_divCardTwoHundredFiftySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 257) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 256) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_prime_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 231584178474632390847141970017375815706539969331281128078915168015826259279872 * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftySeventh_arm2Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftySeventh_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 :=
  card_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_le_card_mul_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_two_pow_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 257) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_two_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 257) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftySeventh_eq_zero_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_eq_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 257) = 0 :=
  sum_divCardTwoHundredFiftySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 257) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 257 :=
  sum_divCardTwoHundredFiftySeventh_prime_pow_const_filter_Ioc hq


end B17SlopeTests

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftySeventh_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_eq_zero_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftySeventh_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_eq_zero_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftySeventh_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_eq_zero_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftySeventh_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_eq_zero_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftySeventh_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_eq_zero_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftySeventh_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_eq_zero_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftySeventh_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_eq_zero_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftySeventh_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_eq_zero_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySixth_le_sum_divCardTwoHundredFiftySeventh_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftySeventh_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_le_sum_divisors_two_hundred_fifty_seventh_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_eq_zero_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftySeventh_prime_pow_const_arm2Only_Ioc
