import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumDivisorCountTwoHundredSeventyFifths

/-!
# B17 slope tests: divisor-count-two-hundred-seventy-sixth-power sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered many arithmetic
functions of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the divisor-count-two-hundred-seventy-sixth-power
identities: divisor-count two-hundred-seventy-fifth power below its two-hundred-seventy-sixth power, prime weights
recover one hundred twenty-one sexvigintillion four hundred sixteen quinquavigintillion eight hundred five quattuorvigintillion seven hundred sixty-four trevigintillion one hundred eight duovigintillion sixty-six unvigintillion nine hundred thirty-two vigintillion four hundred sixty-six novemdecillion three hundred sixty-nine octodecillion one hundred seventy-six septendecillion four hundred sixty-nine sexdecillion nine hundred thirty-one quindecillion six hundred sixty-five quattuordecillion one hundred fifty tredecillion four hundred twenty-seven duodecillion four hundred forty undecillion seven hundred fifty-eight decillion seven hundred twenty nonillion seventy-eight octillion two hundred thirty-eight septillion two hundred seventy-five sextillion six hundred eight quintillion six hundred eighty-one quadrillion five hundred seventeen trillion eight hundred twenty-five billion three hundred twenty-five million five hundred thirty-one thousand one hundred thirty-six times the cardinality, cardinality below the sum
for positive weights, the cardinality-times-bound estimate,
exact recovery on powers of two, domination by the two-hundred-seventy-sixth power of the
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

private theorem divCardTwoHundredSeventySixth_prime_eq {p : ℕ} (hp : p.Prime) :
    (Nat.divisors p).card ^ 276 = 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  norm_num


private theorem one_le_divCardTwoHundredSeventySixth {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (Nat.divisors n).card ^ 276 := by
  have h1 : 1 ∈ Nat.divisors n :=
    Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hcard : 1 ≤ (Nat.divisors n).card :=
    Finset.card_pos.mpr ⟨1, h1⟩
  calc 1 = 1 ^ 276 := by norm_num
  _ ≤ (Nat.divisors n).card ^ 276 :=
      Nat.pow_le_pow_left hcard 276

private theorem divCardTwoHundredSeventySixth_prime_pow_eq {q c : ℕ}
    (hq : q.Prime) :
    (Nat.divisors (q ^ c)).card ^ 276 = (c + 1) ^ 276 := by
  rw [Nat.divisors_prime_pow hq, Finset.card_map,
    Finset.card_range]

private theorem divCardTwoHundredSeventySixth_le_divisors_two_hundred_seventy_sixth (n : ℕ) :
    (Nat.divisors n).card ^ 276 ≤
      (∑ d ∈ Nat.divisors n, d) ^ 276 := by
  apply Nat.pow_le_pow_left _ 276
  have h : (Nat.divisors n).card =
      ∑ _d ∈ Nat.divisors n, 1 := by simp
  rw [h]
  exact Finset.sum_le_sum fun d hd =>
    Nat.pos_of_mem_divisors hd

private theorem divCardTwoHundredSeventySixth_zero_eq :
    (Nat.divisors 0).card ^ 276 = 0 := by
  rw [Nat.divisors_zero]; simp

/-- Generic: divisor-count-two-hundred-seventy-fifth-power sum below divisor-count-two-hundred-seventy-sixth-power
sum over a phase. -/
theorem sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 275) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 276 :=
  Finset.sum_le_sum fun L _ => by
    by_cases hx : (Nat.divisors (f L)).card = 0
    · rw [hx]; norm_num
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hx) (by norm_num)

/-- Generic: prime weights recover one hundred twenty-one sexvigintillion four hundred sixteen quinquavigintillion eight hundred five quattuorvigintillion seven hundred sixty-four trevigintillion one hundred eight duovigintillion sixty-six unvigintillion nine hundred thirty-two vigintillion four hundred sixty-six novemdecillion three hundred sixty-nine octodecillion one hundred seventy-six septendecillion four hundred sixty-nine sexdecillion nine hundred thirty-one quindecillion six hundred sixty-five quattuordecillion one hundred fifty tredecillion four hundred twenty-seven duodecillion four hundred forty undecillion seven hundred fifty-eight decillion seven hundred twenty nonillion seventy-eight octillion two hundred thirty-eight septillion two hundred seventy-five sextillion six hundred eight quintillion six hundred eighty-one quadrillion five hundred seventeen trillion eight hundred twenty-five billion three hundred twenty-five million five hundred thirty-one thousand one hundred thirty-six times the
cardinality under divisor-count-two-hundred-seventy-sixth-power sum over a phase. -/
theorem sum_divCardTwoHundredSeventySixth_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 276) =
      121416805764108066932466369176469931665150427440758720078238275608681517825325531136 * (Finset.filter p (Finset.Ioc J K)).card := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard, Finset.mul_sum]
  exact Finset.sum_congr rfl fun L hL => by
    rw [divCardTwoHundredSeventySixth_prime_eq (h L hL)]; norm_num

/-- Generic: cardinality at most divisor-count-two-hundred-seventy-sixth-power sum
for positive weights over a phase. -/
theorem card_le_sum_divCardTwoHundredSeventySixth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 276 := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    one_le_divCardTwoHundredSeventySixth (h L hL)

/-- Generic: divisor-count-two-hundred-seventy-sixth-power sum at most cardinality
times a bound over a phase. -/
theorem sum_divCardTwoHundredSeventySixth_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (Nat.divisors (f L)).card ^ 276 ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 276) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc _ ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum h
  _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: divisor-count-two-hundred-seventy-sixth-power sum on powers of two
over a phase. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ (f L))).card ^ 276) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L + 1) ^ 276 :=
  Finset.sum_congr rfl fun L _ =>
    divCardTwoHundredSeventySixth_prime_pow_eq Nat.prime_two

/-- Generic: divisor-count-two-hundred-seventy-sixth-power sum dominated by two-hundred-seventy-sixth power of
divisor sum over a phase. -/
theorem sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 276) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (∑ d ∈ Nat.divisors (f L), d) ^ 276 :=
  Finset.sum_le_sum fun L _ =>
    divCardTwoHundredSeventySixth_le_divisors_two_hundred_seventy_sixth (f L)

/-- Generic: constant power of two divisor-count-two-hundred-seventy-sixth-power
sum over a phase. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ c)).card ^ 276) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 276 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredSeventySixth_prime_pow_eq Nat.prime_two]

/-- Generic: divisor-count-two-hundred-seventy-sixth-power sum vanishes on zero
weights over a phase. -/
theorem sum_divCardTwoHundredSeventySixth_eq_zero_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L = 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 276) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  rw [h L hL]
  exact divCardTwoHundredSeventySixth_zero_eq

/-- Generic: constant prime power divisor-count-two-hundred-seventy-sixth-power
sum over a phase. -/
theorem sum_divCardTwoHundredSeventySixth_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (q ^ c)).card ^ 276) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 276 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredSeventySixth_prime_pow_eq hq]

/-- sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm1_Ioc. -/
theorem sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 275) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_prime_arm1_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredSeventySixth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredSeventySixth_arm1_Ioc. -/
theorem card_le_sum_divCardTwoHundredSeventySixth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  card_le_sum_divCardTwoHundredSeventySixth_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_le_card_mul_arm1_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredSeventySixth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_two_pow_arm1_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 276) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm1_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_two_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 276) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_eq_zero_arm1_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_eq_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 0 :=
  sum_divCardTwoHundredSeventySixth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_prime_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 276) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm2_Ioc. -/
theorem sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 275) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_prime_arm2_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredSeventySixth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredSeventySixth_arm2_Ioc. -/
theorem card_le_sum_divCardTwoHundredSeventySixth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  card_le_sum_divCardTwoHundredSeventySixth_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_le_card_mul_arm2_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredSeventySixth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_two_pow_arm2_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 276) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm2_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_two_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 276) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_eq_zero_arm2_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_eq_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 0 :=
  sum_divCardTwoHundredSeventySixth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_prime_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 276) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_either_Ioc. -/
theorem sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 275) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_prime_either_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredSeventySixth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredSeventySixth_either_Ioc. -/
theorem card_le_sum_divCardTwoHundredSeventySixth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  card_le_sum_divCardTwoHundredSeventySixth_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_le_card_mul_either_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredSeventySixth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_two_pow_either_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 276) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_either_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_two_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 276) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_eq_zero_either_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_eq_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 0 :=
  sum_divCardTwoHundredSeventySixth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_prime_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 276) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_both_Ioc. -/
theorem sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 275) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_prime_both_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredSeventySixth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredSeventySixth_both_Ioc. -/
theorem card_le_sum_divCardTwoHundredSeventySixth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  card_le_sum_divCardTwoHundredSeventySixth_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_le_card_mul_both_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredSeventySixth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_two_pow_both_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 276) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_both_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_two_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 276) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_eq_zero_both_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_eq_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 0 :=
  sum_divCardTwoHundredSeventySixth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_prime_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 276) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_neither_Ioc. -/
theorem sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 275) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_prime_neither_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredSeventySixth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredSeventySixth_neither_Ioc. -/
theorem card_le_sum_divCardTwoHundredSeventySixth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  card_le_sum_divCardTwoHundredSeventySixth_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_le_card_mul_neither_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredSeventySixth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_two_pow_neither_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 276) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_neither_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_two_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 276) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_eq_zero_neither_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_eq_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 0 :=
  sum_divCardTwoHundredSeventySixth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_prime_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 276) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 275) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_prime_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredSeventySixth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredSeventySixth_exactlyOne_Ioc. -/
theorem card_le_sum_divCardTwoHundredSeventySixth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  card_le_sum_divCardTwoHundredSeventySixth_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_le_card_mul_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredSeventySixth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_two_pow_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 276) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_two_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 276) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_eq_zero_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_eq_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 0 :=
  sum_divCardTwoHundredSeventySixth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 276) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 275) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_prime_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredSeventySixth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredSeventySixth_arm1Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredSeventySixth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  card_le_sum_divCardTwoHundredSeventySixth_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_le_card_mul_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredSeventySixth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_two_pow_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 276) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_two_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 276) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_eq_zero_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_eq_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 0 :=
  sum_divCardTwoHundredSeventySixth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_prime_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 276) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 275) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_prime_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredSeventySixth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredSeventySixth_arm2Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredSeventySixth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 :=
  card_le_sum_divCardTwoHundredSeventySixth_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_le_card_mul_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredSeventySixth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_two_pow_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 276) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_two_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 276) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredSeventySixth_eq_zero_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_eq_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 276) = 0 :=
  sum_divCardTwoHundredSeventySixth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredSeventySixth_prime_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredSeventySixth_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 276) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 276 :=
  sum_divCardTwoHundredSeventySixth_prime_pow_const_filter_Ioc hq


end B17SlopeTests

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredSeventySixth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_eq_zero_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredSeventySixth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_eq_zero_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredSeventySixth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_eq_zero_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredSeventySixth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_eq_zero_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredSeventySixth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_eq_zero_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredSeventySixth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_eq_zero_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredSeventySixth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_eq_zero_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredSeventySixth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_eq_zero_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventyFifth_le_sum_divCardTwoHundredSeventySixth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredSeventySixth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_le_sum_divisors_two_hundred_seventy_sixth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_eq_zero_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredSeventySixth_prime_pow_const_arm2Only_Ioc
