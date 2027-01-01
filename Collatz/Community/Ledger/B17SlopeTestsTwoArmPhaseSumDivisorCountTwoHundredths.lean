import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumDivisorCountHundredNinetyNinths

/-!
# B17 slope tests: divisor-count-two-hundredth-power sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered many arithmetic
functions of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the divisor-count-two-hundredth-power
identities: divisor-count hundred-ninety-ninth power below its two-hundredth power, prime weights
recover one novemdecillion six hundred six octodecillion nine hundred thirty-eight septendecillion forty-four sexdecillion two hundred fifty-eight quindecillion nine hundred ninety quattuordecillion two hundred seventy-five tredecillion five hundred forty-one duodecillion nine hundred sixty-two undecillion ninety-two decillion three hundred forty-one nonillion one hundred sixty-two octillion six hundred two septillion five hundred twenty-two sextillion two hundred two quintillion nine hundred ninety-three quadrillion seven hundred eighty-two trillion seven hundred ninety-two billion eight hundred thirty-five million three hundred one thousand three hundred seventy-six times the cardinality, cardinality below the sum
for positive weights, the cardinality-times-bound estimate,
exact recovery on powers of two, domination by the two-hundredth power of the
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

private theorem divCardTwoHundredth_prime_eq {p : ℕ} (hp : p.Prime) :
    (Nat.divisors p).card ^ 200 = 1606938044258990275541962092341162602522202993782792835301376 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  norm_num


private theorem one_le_divCardTwoHundredth {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (Nat.divisors n).card ^ 200 := by
  have h1 : 1 ∈ Nat.divisors n :=
    Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hcard : 1 ≤ (Nat.divisors n).card :=
    Finset.card_pos.mpr ⟨1, h1⟩
  calc 1 = 1 ^ 200 := by norm_num
  _ ≤ (Nat.divisors n).card ^ 200 :=
      Nat.pow_le_pow_left hcard 200

private theorem divCardTwoHundredth_prime_pow_eq {q c : ℕ}
    (hq : q.Prime) :
    (Nat.divisors (q ^ c)).card ^ 200 = (c + 1) ^ 200 := by
  rw [Nat.divisors_prime_pow hq, Finset.card_map,
    Finset.card_range]

private theorem divCardTwoHundredth_le_divisors_two_hundredth (n : ℕ) :
    (Nat.divisors n).card ^ 200 ≤
      (∑ d ∈ Nat.divisors n, d) ^ 200 := by
  apply Nat.pow_le_pow_left _ 200
  have h : (Nat.divisors n).card =
      ∑ _d ∈ Nat.divisors n, 1 := by simp
  rw [h]
  exact Finset.sum_le_sum fun d hd =>
    Nat.pos_of_mem_divisors hd

private theorem divCardTwoHundredth_zero_eq :
    (Nat.divisors 0).card ^ 200 = 0 := by
  rw [Nat.divisors_zero]; simp

/-- Generic: divisor-count-hundred-ninety-ninth-power sum below divisor-count-two-hundredth-power
sum over a phase. -/
theorem sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 199) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 200 :=
  Finset.sum_le_sum fun L _ => by
    by_cases hx : (Nat.divisors (f L)).card = 0
    · rw [hx]; norm_num
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hx) (by norm_num)

/-- Generic: prime weights recover one novemdecillion six hundred six octodecillion nine hundred thirty-eight septendecillion forty-four sexdecillion two hundred fifty-eight quindecillion nine hundred ninety quattuordecillion two hundred seventy-five tredecillion five hundred forty-one duodecillion nine hundred sixty-two undecillion ninety-two decillion three hundred forty-one nonillion one hundred sixty-two octillion six hundred two septillion five hundred twenty-two sextillion two hundred two quintillion nine hundred ninety-three quadrillion seven hundred eighty-two trillion seven hundred ninety-two billion eight hundred thirty-five million three hundred one thousand three hundred seventy-six times the
cardinality under divisor-count-two-hundredth-power sum over a phase. -/
theorem sum_divCardTwoHundredth_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 200) =
      1606938044258990275541962092341162602522202993782792835301376 * (Finset.filter p (Finset.Ioc J K)).card := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard, Finset.mul_sum]
  exact Finset.sum_congr rfl fun L hL => by
    rw [divCardTwoHundredth_prime_eq (h L hL)]; norm_num

/-- Generic: cardinality at most divisor-count-two-hundredth-power sum
for positive weights over a phase. -/
theorem card_le_sum_divCardTwoHundredth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 200 := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    one_le_divCardTwoHundredth (h L hL)

/-- Generic: divisor-count-two-hundredth-power sum at most cardinality
times a bound over a phase. -/
theorem sum_divCardTwoHundredth_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (Nat.divisors (f L)).card ^ 200 ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 200) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc _ ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum h
  _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: divisor-count-two-hundredth-power sum on powers of two
over a phase. -/
theorem sum_divCardTwoHundredth_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ (f L))).card ^ 200) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L + 1) ^ 200 :=
  Finset.sum_congr rfl fun L _ =>
    divCardTwoHundredth_prime_pow_eq Nat.prime_two

/-- Generic: divisor-count-two-hundredth-power sum dominated by two-hundredth power of
divisor sum over a phase. -/
theorem sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 200) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (∑ d ∈ Nat.divisors (f L), d) ^ 200 :=
  Finset.sum_le_sum fun L _ =>
    divCardTwoHundredth_le_divisors_two_hundredth (f L)

/-- Generic: constant power of two divisor-count-two-hundredth-power
sum over a phase. -/
theorem sum_divCardTwoHundredth_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ c)).card ^ 200) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 200 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredth_prime_pow_eq Nat.prime_two]

/-- Generic: divisor-count-two-hundredth-power sum vanishes on zero
weights over a phase. -/
theorem sum_divCardTwoHundredth_eq_zero_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L = 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 200) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  rw [h L hL]
  exact divCardTwoHundredth_zero_eq

/-- Generic: constant prime power divisor-count-two-hundredth-power
sum over a phase. -/
theorem sum_divCardTwoHundredth_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (q ^ c)).card ^ 200) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 200 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardTwoHundredth_prime_pow_eq hq]

/-- sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm1_Ioc. -/
theorem sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 199) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_filter_Ioc

/-- sum_divCardTwoHundredth_prime_arm1_Ioc. -/
theorem sum_divCardTwoHundredth_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 1606938044258990275541962092341162602522202993782792835301376 * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredth_arm1_Ioc. -/
theorem card_le_sum_divCardTwoHundredth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  card_le_sum_divCardTwoHundredth_filter_Ioc h

/-- sum_divCardTwoHundredth_le_card_mul_arm1_Ioc. -/
theorem sum_divCardTwoHundredth_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredth_two_pow_arm1_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 200) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm1_Ioc. -/
theorem sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 200 :=
  sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_filter_Ioc

/-- sum_divCardTwoHundredth_two_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 200) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredth_eq_zero_arm1_Ioc. -/
theorem sum_divCardTwoHundredth_eq_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 0 :=
  sum_divCardTwoHundredth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredth_prime_pow_const_arm1_Ioc. -/
theorem sum_divCardTwoHundredth_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 200) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm2_Ioc. -/
theorem sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 199) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_filter_Ioc

/-- sum_divCardTwoHundredth_prime_arm2_Ioc. -/
theorem sum_divCardTwoHundredth_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 1606938044258990275541962092341162602522202993782792835301376 * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredth_arm2_Ioc. -/
theorem card_le_sum_divCardTwoHundredth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  card_le_sum_divCardTwoHundredth_filter_Ioc h

/-- sum_divCardTwoHundredth_le_card_mul_arm2_Ioc. -/
theorem sum_divCardTwoHundredth_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredth_two_pow_arm2_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 200) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm2_Ioc. -/
theorem sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 200 :=
  sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_filter_Ioc

/-- sum_divCardTwoHundredth_two_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 200) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredth_eq_zero_arm2_Ioc. -/
theorem sum_divCardTwoHundredth_eq_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 0 :=
  sum_divCardTwoHundredth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredth_prime_pow_const_arm2_Ioc. -/
theorem sum_divCardTwoHundredth_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 200) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_either_Ioc. -/
theorem sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 199) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_filter_Ioc

/-- sum_divCardTwoHundredth_prime_either_Ioc. -/
theorem sum_divCardTwoHundredth_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 1606938044258990275541962092341162602522202993782792835301376 * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredth_either_Ioc. -/
theorem card_le_sum_divCardTwoHundredth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  card_le_sum_divCardTwoHundredth_filter_Ioc h

/-- sum_divCardTwoHundredth_le_card_mul_either_Ioc. -/
theorem sum_divCardTwoHundredth_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredth_two_pow_either_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 200) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_either_Ioc. -/
theorem sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 200 :=
  sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_filter_Ioc

/-- sum_divCardTwoHundredth_two_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 200) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredth_eq_zero_either_Ioc. -/
theorem sum_divCardTwoHundredth_eq_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 0 :=
  sum_divCardTwoHundredth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredth_prime_pow_const_either_Ioc. -/
theorem sum_divCardTwoHundredth_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 200) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_both_Ioc. -/
theorem sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 199) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_filter_Ioc

/-- sum_divCardTwoHundredth_prime_both_Ioc. -/
theorem sum_divCardTwoHundredth_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 1606938044258990275541962092341162602522202993782792835301376 * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredth_both_Ioc. -/
theorem card_le_sum_divCardTwoHundredth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  card_le_sum_divCardTwoHundredth_filter_Ioc h

/-- sum_divCardTwoHundredth_le_card_mul_both_Ioc. -/
theorem sum_divCardTwoHundredth_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredth_two_pow_both_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 200) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_both_Ioc. -/
theorem sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 200 :=
  sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_filter_Ioc

/-- sum_divCardTwoHundredth_two_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 200) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredth_eq_zero_both_Ioc. -/
theorem sum_divCardTwoHundredth_eq_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 0 :=
  sum_divCardTwoHundredth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredth_prime_pow_const_both_Ioc. -/
theorem sum_divCardTwoHundredth_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 200) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_neither_Ioc. -/
theorem sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 199) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_filter_Ioc

/-- sum_divCardTwoHundredth_prime_neither_Ioc. -/
theorem sum_divCardTwoHundredth_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 1606938044258990275541962092341162602522202993782792835301376 * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredth_neither_Ioc. -/
theorem card_le_sum_divCardTwoHundredth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  card_le_sum_divCardTwoHundredth_filter_Ioc h

/-- sum_divCardTwoHundredth_le_card_mul_neither_Ioc. -/
theorem sum_divCardTwoHundredth_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredth_two_pow_neither_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 200) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_neither_Ioc. -/
theorem sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 200 :=
  sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_filter_Ioc

/-- sum_divCardTwoHundredth_two_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 200) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredth_eq_zero_neither_Ioc. -/
theorem sum_divCardTwoHundredth_eq_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 0 :=
  sum_divCardTwoHundredth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredth_prime_pow_const_neither_Ioc. -/
theorem sum_divCardTwoHundredth_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 200) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_exactlyOne_Ioc. -/
theorem sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 199) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_filter_Ioc

/-- sum_divCardTwoHundredth_prime_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredth_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 1606938044258990275541962092341162602522202993782792835301376 * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredth_exactlyOne_Ioc. -/
theorem card_le_sum_divCardTwoHundredth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  card_le_sum_divCardTwoHundredth_filter_Ioc h

/-- sum_divCardTwoHundredth_le_card_mul_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredth_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredth_two_pow_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 200) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 200 :=
  sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_filter_Ioc

/-- sum_divCardTwoHundredth_two_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 200) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredth_eq_zero_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredth_eq_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 0 :=
  sum_divCardTwoHundredth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredth_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardTwoHundredth_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 200) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm1Only_Ioc. -/
theorem sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 199) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_filter_Ioc

/-- sum_divCardTwoHundredth_prime_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredth_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 1606938044258990275541962092341162602522202993782792835301376 * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredth_arm1Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  card_le_sum_divCardTwoHundredth_filter_Ioc h

/-- sum_divCardTwoHundredth_le_card_mul_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredth_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredth_two_pow_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 200) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 200 :=
  sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_filter_Ioc

/-- sum_divCardTwoHundredth_two_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 200) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredth_eq_zero_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredth_eq_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 0 :=
  sum_divCardTwoHundredth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredth_prime_pow_const_arm1Only_Ioc. -/
theorem sum_divCardTwoHundredth_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 200) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm2Only_Ioc. -/
theorem sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 199) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_filter_Ioc

/-- sum_divCardTwoHundredth_prime_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredth_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 1606938044258990275541962092341162602522202993782792835301376 * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardTwoHundredth_prime_filter_Ioc h

/-- card_le_sum_divCardTwoHundredth_arm2Only_Ioc. -/
theorem card_le_sum_divCardTwoHundredth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 :=
  card_le_sum_divCardTwoHundredth_filter_Ioc h

/-- sum_divCardTwoHundredth_le_card_mul_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredth_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardTwoHundredth_le_card_mul_filter_Ioc h

/-- sum_divCardTwoHundredth_two_pow_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 200) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_filter_Ioc

/-- sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 200 :=
  sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_filter_Ioc

/-- sum_divCardTwoHundredth_two_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredth_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 200) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_two_pow_const_filter_Ioc

/-- sum_divCardTwoHundredth_eq_zero_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredth_eq_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 200) = 0 :=
  sum_divCardTwoHundredth_eq_zero_filter_Ioc h

/-- sum_divCardTwoHundredth_prime_pow_const_arm2Only_Ioc. -/
theorem sum_divCardTwoHundredth_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 200) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 200 :=
  sum_divCardTwoHundredth_prime_pow_const_filter_Ioc hq


end B17SlopeTests

#print axioms B17SlopeTests.sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_eq_zero_filter_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_eq_zero_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_eq_zero_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_eq_zero_either_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_eq_zero_both_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_eq_zero_neither_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_eq_zero_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_eq_zero_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredNinetyNinth_le_sum_divCardTwoHundredth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardTwoHundredth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_le_sum_divisors_two_hundredth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_eq_zero_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardTwoHundredth_prime_pow_const_arm2Only_Ioc
