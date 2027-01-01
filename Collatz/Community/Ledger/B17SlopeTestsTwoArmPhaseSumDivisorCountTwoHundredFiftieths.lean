import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumDivisorCountTwoHundredFortyNinths

/-!
# B17 slope tests: divisor-count-two-hundred-fiftieth-power sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered many arithmetic
functions of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the divisor-count-two-hundred-fiftieth-power
identities: divisor-count two-hundred-forty-ninth power below its two-hundred-fiftieth power, prime weights
recover one quattuorvigintillion eight hundred nine trevigintillion two hundred fifty-one duovigintillion three hundred ninety-four unvigintillion three hundred thirty-three vigintillion sixty-five novemdecillion five hundred fifty-three octodecillion four hundred ninety-three septendecillion two hundred ninety-six sexdecillion six hundred forty quindecillion seven hundred sixty quattuordecillion seven hundred forty-eight tredecillion five hundred sixty duodecillion two hundred seven undecillion three hundred forty-three decillion five hundred ten nonillion four hundred octillion six hundred thirty-three septillion eight hundred thirteen sextillion one hundred sixteen quintillion five hundred twenty-four quadrillion seven hundred fifty trillion one hundred twenty-three billion six hundred forty-two million six hundred fifty thousand six hundred twenty-four times the cardinality, cardinality below the sum
for positive weights, the cardinality-times-bound estimate,
exact recovery on powers of two, domination by the two-hundred-fiftieth power of the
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

private theorem divCardTwoHundredFiftieth_prime_eq {p : ℕ} (hp : p.Prime) :
    (Nat.divisors p).card ^ 250 = 1809251394333065553493296640760748560207343510400633813116524750123642650624 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  norm_num


private theorem one_le_divCardTwoHundredFiftieth {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (Nat.divisors n).card ^ 250 := by
  have h1 : 1 ∈ Nat.divisors n :=
    Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hcard : 1 ≤ (Nat.divisors n).card :=
    Finset.card_pos.mpr ⟨1, h1⟩
  calc 1 = 1 ^ 250 := by norm_num
  _ ≤ (Nat.divisors n).card ^ 250 :=
      Nat.pow_le_pow_left hcard 250

private theorem divCardTwoHundredFiftieth_prime_pow_eq {q c : ℕ}
    (hq : q.Prime) :
    (Nat.divisors (q ^ c)).card ^ 250 = (c + 1) ^ 250 := by
  rw [Nat.divisors_prime_pow hq, Finset.card_map,
    Finset.card_range]

private theorem divCardTwoHundredFiftieth_le_divisors_two_hundred_fiftieth (n : ℕ) :
    (Nat.divisors n).card ^ 250 ≤
      (∑ d ∈ Nat.divisors n, d) ^ 250 := by
  apply Nat.pow_le_pow_left _ 250
  have h : (Nat.divisors n).card =
      ∑ _d ∈ Nat.divisors n, 1 := by simp
  rw [h]
  exact Finset.sum_le_sum fun d hd =>
    Nat.pos_of_mem_divisors hd

private theorem divCardTwoHundredFiftieth_zero_eq :
    (Nat.divisors 0).card ^ 250 = 0 := by
  rw [Nat.divisors_zero]; simp

/-- Generic: divisor-count-two-hundred-forty-ninth-power sum below divisor-count-two-hundred-fiftieth-power
sum over a phase. -/
theorem sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 249) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 250 :=
  Finset.sum_le_sum fun L _ => by
    by_cases hx : (Nat.divisors (f L)).card = 0
    · rw [hx]; norm_num
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hx) (by norm_num)

/-- Generic: prime weights recover one quattuorvigintillion eight hundred nine trevigintillion two hundred fifty-one duovigintillion three hundred ninety-four unvigintillion three hundred thirty-three vigintillion sixty-five novemdecillion five hundred fifty-three octodecillion four hundred ninety-three septendecillion two hundred ninety-six sexdecillion six hundred forty quindecillion seven hundred sixty quattuordecillion seven hundred forty-eight tredecillion five hundred sixty duodecillion two hundred seven undecillion three hundred forty-three decillion five hundred ten nonillion four hundred octillion six hundred thirty-three septillion eight hundred thirteen sextillion one hundred sixteen quintillion five hundred twenty-four quadrillion seven hundred fifty trillion one hundred twenty-three billion six hundred forty-two million six hundred fifty thousand six hundred twenty-four times the
cardinality under divisor-count-two-hundred-fiftieth-power sum over a phase. -/
theorem sum_divCardTwoHundredFiftieth_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 250) =
      1809251394333065553493296640760748560207343510400633813116524750123642650624 * (Finset.filter p (Finset.Ioc J K)).card := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard, Finset.mul_sum]
  exact Finset.sum_congr rfl fun L hL => by
    rw [divCardTwoHundredFiftieth_prime_eq (h L hL)]; norm_num

/-- Generic: cardinality at most divisor-count-two-hundred-fiftieth-power sum
for positive weights over a phase. -/
theorem card_le_sum_divCardTwoHundredFiftieth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 250 := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    one_le_divCardTwoHundredFiftieth (h L hL)

/-- Generic: divisor-count-two-hundred-fiftieth-power sum at most cardinality
times a bound over a phase. -/
theorem sum_divCardTwoHundredFiftieth_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (Nat.divisors (f L)).card ^ 250 ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 250) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc _ ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum h
  _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: divisor-count-two-hundred-fiftieth-power sum on powers of two
over a phase. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ (f L))).card ^ 250) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L + 1) ^ 250 :=
  Finset.sum_congr rfl fun L _ =>
    divCardTwoHundredFiftieth_prime_pow_eq Nat.prime_two

/-- Generic: divisor-count-two-hundred-fiftieth-power sum dominated by two-hundred-fiftieth power of
divisor sum over a phase. -/
theorem sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 250) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (∑ d ∈ Nat.divisors (f L), d) ^ 250 :=
  Finset.sum_le_sum fun L _ =>
    divCardTwoHundredFiftieth_le_divisors_two_hundred_fiftieth (f L)

/-- Generic: constant power of two divisor-count-two-hundred-fiftieth-power
sum over a phase. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ c)).card ^ 250) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 250 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredFiftieth_prime_pow_eq Nat.prime_two]

/-- Generic: divisor-count-two-hundred-fiftieth-power sum vanishes on zero
weights over a phase. -/
theorem sum_divCardTwoHundredFiftieth_eq_zero_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L = 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 250) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  rw [h L hL]
  exact divCardTwoHundredFiftieth_zero_eq

/-- Generic: constant prime power divisor-count-two-hundred-fiftieth-power
sum over a phase. -/
theorem sum_divCardTwoHundredFiftieth_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (q ^ c)).card ^ 250) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 250 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredFiftieth_prime_pow_eq hq]

/-- sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm1_Ioc. -/
theorem sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 249) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_prime_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 1809251394333065553493296640760748560207343510400633813116524750123642650624 * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftieth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftieth_arm1_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftieth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  card_le_sum_divCardTwoHundredFiftieth_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_le_card_mul_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftieth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_two_pow_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 250) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 250 :=
  sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_two_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 250) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_eq_zero_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_eq_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 0 :=
  sum_divCardTwoHundredFiftieth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_prime_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 250) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm2_Ioc. -/
theorem sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 249) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_prime_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 1809251394333065553493296640760748560207343510400633813116524750123642650624 * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftieth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftieth_arm2_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftieth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  card_le_sum_divCardTwoHundredFiftieth_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_le_card_mul_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftieth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_two_pow_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 250) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 250 :=
  sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_two_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 250) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_eq_zero_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_eq_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 0 :=
  sum_divCardTwoHundredFiftieth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_prime_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 250) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_either_Ioc. -/
theorem sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 249) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_prime_either_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 1809251394333065553493296640760748560207343510400633813116524750123642650624 * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftieth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftieth_either_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftieth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  card_le_sum_divCardTwoHundredFiftieth_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_le_card_mul_either_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftieth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_two_pow_either_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 250) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_either_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 250 :=
  sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_two_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 250) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_eq_zero_either_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_eq_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 0 :=
  sum_divCardTwoHundredFiftieth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_prime_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 250) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_both_Ioc. -/
theorem sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 249) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_prime_both_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 1809251394333065553493296640760748560207343510400633813116524750123642650624 * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftieth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftieth_both_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftieth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  card_le_sum_divCardTwoHundredFiftieth_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_le_card_mul_both_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftieth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_two_pow_both_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 250) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_both_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 250 :=
  sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_two_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 250) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_eq_zero_both_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_eq_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 0 :=
  sum_divCardTwoHundredFiftieth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_prime_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 250) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_neither_Ioc. -/
theorem sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 249) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_prime_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 1809251394333065553493296640760748560207343510400633813116524750123642650624 * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftieth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftieth_neither_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftieth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  card_le_sum_divCardTwoHundredFiftieth_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_le_card_mul_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftieth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_two_pow_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 250) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 250 :=
  sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_two_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 250) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_eq_zero_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_eq_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 0 :=
  sum_divCardTwoHundredFiftieth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_prime_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 250) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 249) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_prime_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 1809251394333065553493296640760748560207343510400633813116524750123642650624 * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftieth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftieth_exactlyOne_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftieth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  card_le_sum_divCardTwoHundredFiftieth_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_le_card_mul_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftieth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_two_pow_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 250) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 250 :=
  sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_two_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 250) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_eq_zero_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_eq_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 0 :=
  sum_divCardTwoHundredFiftieth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 250) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 249) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_prime_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 1809251394333065553493296640760748560207343510400633813116524750123642650624 * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftieth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftieth_arm1Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftieth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  card_le_sum_divCardTwoHundredFiftieth_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_le_card_mul_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftieth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_two_pow_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 250) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 250 :=
  sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_two_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 250) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_eq_zero_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_eq_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 0 :=
  sum_divCardTwoHundredFiftieth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_prime_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 250) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_prime_pow_const_filter_Ioc hq

/-- sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 249) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_prime_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 1809251394333065553493296640760748560207343510400633813116524750123642650624 * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredFiftieth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredFiftieth_arm2Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredFiftieth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 :=
  card_le_sum_divCardTwoHundredFiftieth_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_le_card_mul_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredFiftieth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_two_pow_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 250) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 250 :=
  sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_two_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 250) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredFiftieth_eq_zero_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_eq_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 250) = 0 :=
  sum_divCardTwoHundredFiftieth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredFiftieth_prime_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredFiftieth_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 250) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 250 :=
  sum_divCardTwoHundredFiftieth_prime_pow_const_filter_Ioc hq


end B17SlopeTests

#print axioms B17SlopeTests.sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftieth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_eq_zero_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftieth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_eq_zero_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftieth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_eq_zero_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftieth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_eq_zero_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftieth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_eq_zero_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftieth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_eq_zero_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftieth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_eq_zero_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftieth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_eq_zero_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFortyNinth_le_sum_divCardTwoHundredFiftieth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredFiftieth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_le_sum_divisors_two_hundred_fiftieth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_eq_zero_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredFiftieth_prime_pow_const_arm2Only_Ioc
