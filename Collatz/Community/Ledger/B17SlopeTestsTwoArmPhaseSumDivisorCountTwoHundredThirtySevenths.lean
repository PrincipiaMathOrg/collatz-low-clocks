import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumDivisorCountTwoHundredThirtySixths

/-!
# B17 slope tests: divisor-count-two-hundred-thirty-seventh-power sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered many arithmetic
functions of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the divisor-count-two-hundred-thirty-seventh-power
identities: divisor-count two-hundred-thirty-sixth power below its two-hundred-thirty-seventh power, prime weights
recover two hundred twenty duovigintillion eight hundred fifty-five unvigintillion eight hundred eighty-three vigintillion ninety-seven novemdecillion two hundred ninety-eight octodecillion forty-one septendecillion one hundred ninety-seven sexdecillion nine hundred twelve quindecillion one hundred eighty-seven quattuordecillion five hundred ninety-two tredecillion eight hundred sixty-four duodecillion eight hundred fourteen undecillion four hundred seventy-eight decillion four hundred thirty-five nonillion four hundred eighty-seven octillion one hundred nine septillion four hundred fifty-two sextillion three hundred sixty-nine quintillion seven hundred sixty-five quadrillion two hundred trillion seven hundred seventy-five billion one hundred sixty-one million five hundred seventy-seven thousand four hundred seventy-two times the cardinality, cardinality below the sum
for positive weights, the cardinality-times-bound estimate,
exact recovery on powers of two, domination by the two-hundred-thirty-seventh power of the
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

private theorem divCardTwoHundredThirtySeventh_prime_eq {p : ℕ} (hp : p.Prime) :
    (Nat.divisors p).card ^ 237 = 220855883097298041197912187592864814478435487109452369765200775161577472 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  norm_num


private theorem one_le_divCardTwoHundredThirtySeventh {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (Nat.divisors n).card ^ 237 := by
  have h1 : 1 ∈ Nat.divisors n :=
    Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hcard : 1 ≤ (Nat.divisors n).card :=
    Finset.card_pos.mpr ⟨1, h1⟩
  calc 1 = 1 ^ 237 := by norm_num
  _ ≤ (Nat.divisors n).card ^ 237 :=
      Nat.pow_le_pow_left hcard 237

private theorem divCardTwoHundredThirtySeventh_prime_pow_eq {q c : ℕ}
    (hq : q.Prime) :
    (Nat.divisors (q ^ c)).card ^ 237 = (c + 1) ^ 237 := by
  rw [Nat.divisors_prime_pow hq, Finset.card_map,
    Finset.card_range]

private theorem divCardTwoHundredThirtySeventh_le_divisors_two_hundred_thirty_seventh (n : ℕ) :
    (Nat.divisors n).card ^ 237 ≤
      (∑ d ∈ Nat.divisors n, d) ^ 237 := by
  apply Nat.pow_le_pow_left _ 237
  have h : (Nat.divisors n).card =
      ∑ _d ∈ Nat.divisors n, 1 := by simp
  rw [h]
  exact Finset.sum_le_sum fun d hd =>
    Nat.pos_of_mem_divisors hd

private theorem divCardTwoHundredThirtySeventh_zero_eq :
    (Nat.divisors 0).card ^ 237 = 0 := by
  rw [Nat.divisors_zero]; simp

/-- Generic: divisor-count-two-hundred-thirty-sixth-power sum below divisor-count-two-hundred-thirty-seventh-power
sum over a phase. -/
theorem sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 236) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 237 :=
  Finset.sum_le_sum fun L _ => by
    by_cases hx : (Nat.divisors (f L)).card = 0
    · rw [hx]; norm_num
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hx) (by norm_num)

/-- Generic: prime weights recover two hundred twenty duovigintillion eight hundred fifty-five unvigintillion eight hundred eighty-three vigintillion ninety-seven novemdecillion two hundred ninety-eight octodecillion forty-one septendecillion one hundred ninety-seven sexdecillion nine hundred twelve quindecillion one hundred eighty-seven quattuordecillion five hundred ninety-two tredecillion eight hundred sixty-four duodecillion eight hundred fourteen undecillion four hundred seventy-eight decillion four hundred thirty-five nonillion four hundred eighty-seven octillion one hundred nine septillion four hundred fifty-two sextillion three hundred sixty-nine quintillion seven hundred sixty-five quadrillion two hundred trillion seven hundred seventy-five billion one hundred sixty-one million five hundred seventy-seven thousand four hundred seventy-two times the
cardinality under divisor-count-two-hundred-thirty-seventh-power sum over a phase. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 237) =
      220855883097298041197912187592864814478435487109452369765200775161577472 * (Finset.filter p (Finset.Ioc J K)).card := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard, Finset.mul_sum]
  exact Finset.sum_congr rfl fun L hL => by
    rw [divCardTwoHundredThirtySeventh_prime_eq (h L hL)]; norm_num

/-- Generic: cardinality at most divisor-count-two-hundred-thirty-seventh-power sum
for positive weights over a phase. -/
theorem card_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 237 := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    one_le_divCardTwoHundredThirtySeventh (h L hL)

/-- Generic: divisor-count-two-hundred-thirty-seventh-power sum at most cardinality
times a bound over a phase. -/
theorem sum_divCardTwoHundredThirtySeventh_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (Nat.divisors (f L)).card ^ 237 ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 237) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc _ ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum h
  _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: divisor-count-two-hundred-thirty-seventh-power sum on powers of two
over a phase. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ (f L))).card ^ 237) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L + 1) ^ 237 :=
  Finset.sum_congr rfl fun L _ =>
    divCardTwoHundredThirtySeventh_prime_pow_eq Nat.prime_two

/-- Generic: divisor-count-two-hundred-thirty-seventh-power sum dominated by two-hundred-thirty-seventh power of
divisor sum over a phase. -/
theorem sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 237) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (∑ d ∈ Nat.divisors (f L), d) ^ 237 :=
  Finset.sum_le_sum fun L _ =>
    divCardTwoHundredThirtySeventh_le_divisors_two_hundred_thirty_seventh (f L)

/-- Generic: constant power of two divisor-count-two-hundred-thirty-seventh-power
sum over a phase. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ c)).card ^ 237) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 237 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredThirtySeventh_prime_pow_eq Nat.prime_two]

/-- Generic: divisor-count-two-hundred-thirty-seventh-power sum vanishes on zero
weights over a phase. -/
theorem sum_divCardTwoHundredThirtySeventh_eq_zero_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L = 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 237) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  rw [h L hL]
  exact divCardTwoHundredThirtySeventh_zero_eq

/-- Generic: constant prime power divisor-count-two-hundred-thirty-seventh-power
sum over a phase. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (q ^ c)).card ^ 237) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 237 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredThirtySeventh_prime_pow_eq hq]

/-- sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm1_Ioc. -/
theorem sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 236) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_prime_arm1_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 220855883097298041197912187592864814478435487109452369765200775161577472 * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredThirtySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredThirtySeventh_arm1_Ioc. -/
theorem card_le_sum_divCardTwoHundredThirtySeventh_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  card_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_le_card_mul_arm1_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredThirtySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_two_pow_arm1_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 237) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm1_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_two_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 237) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_eq_zero_arm1_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_eq_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 0 :=
  sum_divCardTwoHundredThirtySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 237) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm2_Ioc. -/
theorem sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 236) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_prime_arm2_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 220855883097298041197912187592864814478435487109452369765200775161577472 * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredThirtySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredThirtySeventh_arm2_Ioc. -/
theorem card_le_sum_divCardTwoHundredThirtySeventh_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  card_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_le_card_mul_arm2_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredThirtySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_two_pow_arm2_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 237) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm2_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_two_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 237) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_eq_zero_arm2_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_eq_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 0 :=
  sum_divCardTwoHundredThirtySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 237) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_either_Ioc. -/
theorem sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 236) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_prime_either_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 220855883097298041197912187592864814478435487109452369765200775161577472 * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredThirtySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredThirtySeventh_either_Ioc. -/
theorem card_le_sum_divCardTwoHundredThirtySeventh_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  card_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_le_card_mul_either_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredThirtySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_two_pow_either_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 237) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_either_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_two_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 237) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_eq_zero_either_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_eq_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 0 :=
  sum_divCardTwoHundredThirtySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_prime_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 237) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_both_Ioc. -/
theorem sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 236) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_prime_both_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 220855883097298041197912187592864814478435487109452369765200775161577472 * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredThirtySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredThirtySeventh_both_Ioc. -/
theorem card_le_sum_divCardTwoHundredThirtySeventh_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  card_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_le_card_mul_both_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredThirtySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_two_pow_both_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 237) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_both_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_two_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 237) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_eq_zero_both_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_eq_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 0 :=
  sum_divCardTwoHundredThirtySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_prime_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 237) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_neither_Ioc. -/
theorem sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 236) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_prime_neither_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 220855883097298041197912187592864814478435487109452369765200775161577472 * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredThirtySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredThirtySeventh_neither_Ioc. -/
theorem card_le_sum_divCardTwoHundredThirtySeventh_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  card_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_le_card_mul_neither_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredThirtySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_two_pow_neither_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 237) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_neither_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_two_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 237) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_eq_zero_neither_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_eq_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 0 :=
  sum_divCardTwoHundredThirtySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_prime_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 237) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 236) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_prime_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 220855883097298041197912187592864814478435487109452369765200775161577472 * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredThirtySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredThirtySeventh_exactlyOne_Ioc. -/
theorem card_le_sum_divCardTwoHundredThirtySeventh_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  card_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_le_card_mul_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredThirtySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_two_pow_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 237) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_two_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 237) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_eq_zero_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_eq_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 0 :=
  sum_divCardTwoHundredThirtySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 237) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 236) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_prime_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 220855883097298041197912187592864814478435487109452369765200775161577472 * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredThirtySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredThirtySeventh_arm1Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredThirtySeventh_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  card_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_le_card_mul_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredThirtySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_two_pow_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 237) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_two_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 237) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_eq_zero_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_eq_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 0 :=
  sum_divCardTwoHundredThirtySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 237) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 236) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_prime_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 220855883097298041197912187592864814478435487109452369765200775161577472 * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredThirtySeventh_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredThirtySeventh_arm2Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredThirtySeventh_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 :=
  card_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_le_card_mul_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredThirtySeventh_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_two_pow_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 237) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_two_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 237) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredThirtySeventh_eq_zero_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_eq_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 237) = 0 :=
  sum_divCardTwoHundredThirtySeventh_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 237) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 237 :=
  sum_divCardTwoHundredThirtySeventh_prime_pow_const_filter_Ioc hq


end B17SlopeTests

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredThirtySeventh_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_eq_zero_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredThirtySeventh_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_eq_zero_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredThirtySeventh_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_eq_zero_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredThirtySeventh_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_eq_zero_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredThirtySeventh_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_eq_zero_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredThirtySeventh_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_eq_zero_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredThirtySeventh_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_eq_zero_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredThirtySeventh_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_eq_zero_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySixth_le_sum_divCardTwoHundredThirtySeventh_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredThirtySeventh_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_le_sum_divisors_two_hundred_thirty_seventh_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_eq_zero_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredThirtySeventh_prime_pow_const_arm2Only_Ioc
