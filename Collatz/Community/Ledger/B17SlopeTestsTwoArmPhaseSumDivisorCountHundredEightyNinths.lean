import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumDivisorCountHundredEightyEighths

/-!
# B17 slope tests: divisor-count-hundred-eighty-ninth-power sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered many arithmetic
functions of arbitrary nonnegative weights over each arm phase
in a horizon window.  Here are the divisor-count-hundred-eighty-ninth-power
identities: divisor-count hundred-eighty-eighth power below its hundred-eighty-ninth power, prime weights
recover seven hundred eighty-four septendecillion six hundred thirty-seven sexdecillion seven hundred sixteen quindecillion nine hundred twenty-three quattuordecillion three hundred thirty-five tredecillion ninety-five duodecillion four hundred seventy-nine undecillion four hundred seventy-three decillion six hundred seventy-seven nonillion nine hundred octillion nine hundred fifty-eight septillion three hundred two sextillion twelve quintillion seven hundred ninety-four quadrillion four hundred thirty trillion five hundred fifty-eight billion four million three hundred fourteen thousand one hundred twelve times the cardinality, cardinality below the sum
for positive weights, the cardinality-times-bound estimate,
exact recovery on powers of two, domination by the hundred-eighty-ninth power of the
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

private theorem divCardHundredEightyNinth_prime_eq {p : ℕ} (hp : p.Prime) :
    (Nat.divisors p).card ^ 189 = 784637716923335095479473677900958302012794430558004314112 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  norm_num


private theorem one_le_divCardHundredEightyNinth {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (Nat.divisors n).card ^ 189 := by
  have h1 : 1 ∈ Nat.divisors n :=
    Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hcard : 1 ≤ (Nat.divisors n).card :=
    Finset.card_pos.mpr ⟨1, h1⟩
  calc 1 = 1 ^ 189 := by norm_num
  _ ≤ (Nat.divisors n).card ^ 189 :=
      Nat.pow_le_pow_left hcard 189

private theorem divCardHundredEightyNinth_prime_pow_eq {q c : ℕ}
    (hq : q.Prime) :
    (Nat.divisors (q ^ c)).card ^ 189 = (c + 1) ^ 189 := by
  rw [Nat.divisors_prime_pow hq, Finset.card_map,
    Finset.card_range]

private theorem divCardHundredEightyNinth_le_divisors_hundred_eighty_ninth (n : ℕ) :
    (Nat.divisors n).card ^ 189 ≤
      (∑ d ∈ Nat.divisors n, d) ^ 189 := by
  apply Nat.pow_le_pow_left _ 189
  have h : (Nat.divisors n).card =
      ∑ _d ∈ Nat.divisors n, 1 := by simp
  rw [h]
  exact Finset.sum_le_sum fun d hd =>
    Nat.pos_of_mem_divisors hd

private theorem divCardHundredEightyNinth_zero_eq :
    (Nat.divisors 0).card ^ 189 = 0 := by
  rw [Nat.divisors_zero]; simp

/-- Generic: divisor-count-hundred-eighty-eighth-power sum below divisor-count-hundred-eighty-ninth-power
sum over a phase. -/
theorem sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 188) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 189 :=
  Finset.sum_le_sum fun L _ => by
    by_cases hx : (Nat.divisors (f L)).card = 0
    · rw [hx]; norm_num
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hx) (by norm_num)

/-- Generic: prime weights recover seven hundred eighty-four septendecillion six hundred thirty-seven sexdecillion seven hundred sixteen quindecillion nine hundred twenty-three quattuordecillion three hundred thirty-five tredecillion ninety-five duodecillion four hundred seventy-nine undecillion four hundred seventy-three decillion six hundred seventy-seven nonillion nine hundred octillion nine hundred fifty-eight septillion three hundred two sextillion twelve quintillion seven hundred ninety-four quadrillion four hundred thirty trillion five hundred fifty-eight billion four million three hundred fourteen thousand one hundred twelve times the
cardinality under divisor-count-hundred-eighty-ninth-power sum over a phase. -/
theorem sum_divCardHundredEightyNinth_prime_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (f L).Prime) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 189) =
      784637716923335095479473677900958302012794430558004314112 * (Finset.filter p (Finset.Ioc J K)).card := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard, Finset.mul_sum]
  exact Finset.sum_congr rfl fun L hL => by
    rw [divCardHundredEightyNinth_prime_eq (h L hL)]; norm_num

/-- Generic: cardinality at most divisor-count-hundred-eighty-ninth-power sum
for positive weights over a phase. -/
theorem card_le_sum_divCardHundredEightyNinth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      1 ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 189 := by
  have hcard : (Finset.filter p (Finset.Ioc J K)).card =
      ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1 := by
    simp
  rw [hcard]
  exact Finset.sum_le_sum fun L hL =>
    one_le_divCardHundredEightyNinth (h L hL)

/-- Generic: divisor-count-hundred-eighty-ninth-power sum at most cardinality
times a bound over a phase. -/
theorem sum_divCardHundredEightyNinth_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      (Nat.divisors (f L)).card ^ 189 ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 189) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  calc _ ≤ ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), M :=
        Finset.sum_le_sum h
  _ = (Finset.filter p (Finset.Ioc J K)).card * M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: divisor-count-hundred-eighty-ninth-power sum on powers of two
over a phase. -/
theorem sum_divCardHundredEightyNinth_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ (f L))).card ^ 189) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L + 1) ^ 189 :=
  Finset.sum_congr rfl fun L _ =>
    divCardHundredEightyNinth_prime_pow_eq Nat.prime_two

/-- Generic: divisor-count-hundred-eighty-ninth-power sum dominated by hundred-eighty-ninth power of
divisor sum over a phase. -/
theorem sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 189) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (∑ d ∈ Nat.divisors (f L), d) ^ 189 :=
  Finset.sum_le_sum fun L _ =>
    divCardHundredEightyNinth_le_divisors_hundred_eighty_ninth (f L)

/-- Generic: constant power of two divisor-count-hundred-eighty-ninth-power
sum over a phase. -/
theorem sum_divCardHundredEightyNinth_two_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (2 ^ c)).card ^ 189) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 189 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardHundredEightyNinth_prime_pow_eq Nat.prime_two]

/-- Generic: divisor-count-hundred-eighty-ninth-power sum vanishes on zero
weights over a phase. -/
theorem sum_divCardHundredEightyNinth_eq_zero_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L = 0) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (f L)).card ^ 189) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  rw [h L hL]
  exact divCardHundredEightyNinth_zero_eq

/-- Generic: constant prime power divisor-count-hundred-eighty-ninth-power
sum over a phase. -/
theorem sum_divCardHundredEightyNinth_prime_pow_const_filter_Ioc
    {p : ℕ → Prop} {J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.divisors (q ^ c)).card ^ 189) =
      (Finset.filter p (Finset.Ioc J K)).card *
        (c + 1) ^ 189 := by
  rw [Finset.sum_const, smul_eq_mul,
    divCardHundredEightyNinth_prime_pow_eq hq]

/-- sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm1_Ioc. -/
theorem sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 188) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_filter_Ioc

/-- sum_divCardHundredEightyNinth_prime_arm1_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 784637716923335095479473677900958302012794430558004314112 * (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardHundredEightyNinth_prime_filter_Ioc h

/-- card_le_sum_divCardHundredEightyNinth_arm1_Ioc. -/
theorem card_le_sum_divCardHundredEightyNinth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  card_le_sum_divCardHundredEightyNinth_filter_Ioc h

/-- sum_divCardHundredEightyNinth_le_card_mul_arm1_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardHundredEightyNinth_le_card_mul_filter_Ioc h

/-- sum_divCardHundredEightyNinth_two_pow_arm1_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 189) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_filter_Ioc

/-- sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm1_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 189 :=
  sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_filter_Ioc

/-- sum_divCardHundredEightyNinth_two_pow_const_arm1_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_const_arm1_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 189) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_const_filter_Ioc

/-- sum_divCardHundredEightyNinth_eq_zero_arm1_Ioc. -/
theorem sum_divCardHundredEightyNinth_eq_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 0 :=
  sum_divCardHundredEightyNinth_eq_zero_filter_Ioc h

/-- sum_divCardHundredEightyNinth_prime_pow_const_arm1_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_pow_const_arm1_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 189) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm2_Ioc. -/
theorem sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 188) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_filter_Ioc

/-- sum_divCardHundredEightyNinth_prime_arm2_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 784637716923335095479473677900958302012794430558004314112 * (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardHundredEightyNinth_prime_filter_Ioc h

/-- card_le_sum_divCardHundredEightyNinth_arm2_Ioc. -/
theorem card_le_sum_divCardHundredEightyNinth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  card_le_sum_divCardHundredEightyNinth_filter_Ioc h

/-- sum_divCardHundredEightyNinth_le_card_mul_arm2_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardHundredEightyNinth_le_card_mul_filter_Ioc h

/-- sum_divCardHundredEightyNinth_two_pow_arm2_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 189) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_filter_Ioc

/-- sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm2_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 189 :=
  sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_filter_Ioc

/-- sum_divCardHundredEightyNinth_two_pow_const_arm2_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_const_arm2_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 189) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_const_filter_Ioc

/-- sum_divCardHundredEightyNinth_eq_zero_arm2_Ioc. -/
theorem sum_divCardHundredEightyNinth_eq_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 0 :=
  sum_divCardHundredEightyNinth_eq_zero_filter_Ioc h

/-- sum_divCardHundredEightyNinth_prime_pow_const_arm2_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_pow_const_arm2_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 189) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_either_Ioc. -/
theorem sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 188) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_filter_Ioc

/-- sum_divCardHundredEightyNinth_prime_either_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 784637716923335095479473677900958302012794430558004314112 * (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardHundredEightyNinth_prime_filter_Ioc h

/-- card_le_sum_divCardHundredEightyNinth_either_Ioc. -/
theorem card_le_sum_divCardHundredEightyNinth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  card_le_sum_divCardHundredEightyNinth_filter_Ioc h

/-- sum_divCardHundredEightyNinth_le_card_mul_either_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardHundredEightyNinth_le_card_mul_filter_Ioc h

/-- sum_divCardHundredEightyNinth_two_pow_either_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 189) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_filter_Ioc

/-- sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_either_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 189 :=
  sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_filter_Ioc

/-- sum_divCardHundredEightyNinth_two_pow_const_either_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_const_either_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 189) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_const_filter_Ioc

/-- sum_divCardHundredEightyNinth_eq_zero_either_Ioc. -/
theorem sum_divCardHundredEightyNinth_eq_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 0 :=
  sum_divCardHundredEightyNinth_eq_zero_filter_Ioc h

/-- sum_divCardHundredEightyNinth_prime_pow_const_either_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_pow_const_either_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 189) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_both_Ioc. -/
theorem sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 188) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_filter_Ioc

/-- sum_divCardHundredEightyNinth_prime_both_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 784637716923335095479473677900958302012794430558004314112 * (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardHundredEightyNinth_prime_filter_Ioc h

/-- card_le_sum_divCardHundredEightyNinth_both_Ioc. -/
theorem card_le_sum_divCardHundredEightyNinth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  card_le_sum_divCardHundredEightyNinth_filter_Ioc h

/-- sum_divCardHundredEightyNinth_le_card_mul_both_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardHundredEightyNinth_le_card_mul_filter_Ioc h

/-- sum_divCardHundredEightyNinth_two_pow_both_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 189) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_filter_Ioc

/-- sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_both_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 189 :=
  sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_filter_Ioc

/-- sum_divCardHundredEightyNinth_two_pow_const_both_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_const_both_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 189) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_const_filter_Ioc

/-- sum_divCardHundredEightyNinth_eq_zero_both_Ioc. -/
theorem sum_divCardHundredEightyNinth_eq_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 0 :=
  sum_divCardHundredEightyNinth_eq_zero_filter_Ioc h

/-- sum_divCardHundredEightyNinth_prime_pow_const_both_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_pow_const_both_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 189) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_neither_Ioc. -/
theorem sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 188) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_filter_Ioc

/-- sum_divCardHundredEightyNinth_prime_neither_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 784637716923335095479473677900958302012794430558004314112 * (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardHundredEightyNinth_prime_filter_Ioc h

/-- card_le_sum_divCardHundredEightyNinth_neither_Ioc. -/
theorem card_le_sum_divCardHundredEightyNinth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  card_le_sum_divCardHundredEightyNinth_filter_Ioc h

/-- sum_divCardHundredEightyNinth_le_card_mul_neither_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardHundredEightyNinth_le_card_mul_filter_Ioc h

/-- sum_divCardHundredEightyNinth_two_pow_neither_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 189) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_filter_Ioc

/-- sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_neither_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 189 :=
  sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_filter_Ioc

/-- sum_divCardHundredEightyNinth_two_pow_const_neither_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_const_neither_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 189) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_const_filter_Ioc

/-- sum_divCardHundredEightyNinth_eq_zero_neither_Ioc. -/
theorem sum_divCardHundredEightyNinth_eq_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 0 :=
  sum_divCardHundredEightyNinth_eq_zero_filter_Ioc h

/-- sum_divCardHundredEightyNinth_prime_pow_const_neither_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_pow_const_neither_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 189) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_exactlyOne_Ioc. -/
theorem sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 188) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_filter_Ioc

/-- sum_divCardHundredEightyNinth_prime_exactlyOne_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 784637716923335095479473677900958302012794430558004314112 * (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardHundredEightyNinth_prime_filter_Ioc h

/-- card_le_sum_divCardHundredEightyNinth_exactlyOne_Ioc. -/
theorem card_le_sum_divCardHundredEightyNinth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  card_le_sum_divCardHundredEightyNinth_filter_Ioc h

/-- sum_divCardHundredEightyNinth_le_card_mul_exactlyOne_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardHundredEightyNinth_le_card_mul_filter_Ioc h

/-- sum_divCardHundredEightyNinth_two_pow_exactlyOne_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 189) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_filter_Ioc

/-- sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_exactlyOne_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 189 :=
  sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_filter_Ioc

/-- sum_divCardHundredEightyNinth_two_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_const_exactlyOne_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 189) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_const_filter_Ioc

/-- sum_divCardHundredEightyNinth_eq_zero_exactlyOne_Ioc. -/
theorem sum_divCardHundredEightyNinth_eq_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 0 :=
  sum_divCardHundredEightyNinth_eq_zero_filter_Ioc h

/-- sum_divCardHundredEightyNinth_prime_pow_const_exactlyOne_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_pow_const_exactlyOne_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 189) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm1Only_Ioc. -/
theorem sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 188) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_filter_Ioc

/-- sum_divCardHundredEightyNinth_prime_arm1Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 784637716923335095479473677900958302012794430558004314112 * (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardHundredEightyNinth_prime_filter_Ioc h

/-- card_le_sum_divCardHundredEightyNinth_arm1Only_Ioc. -/
theorem card_le_sum_divCardHundredEightyNinth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  card_le_sum_divCardHundredEightyNinth_filter_Ioc h

/-- sum_divCardHundredEightyNinth_le_card_mul_arm1Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardHundredEightyNinth_le_card_mul_filter_Ioc h

/-- sum_divCardHundredEightyNinth_two_pow_arm1Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 189) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_filter_Ioc

/-- sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm1Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 189 :=
  sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_filter_Ioc

/-- sum_divCardHundredEightyNinth_two_pow_const_arm1Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_const_arm1Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 189) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_const_filter_Ioc

/-- sum_divCardHundredEightyNinth_eq_zero_arm1Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_eq_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 0 :=
  sum_divCardHundredEightyNinth_eq_zero_filter_Ioc h

/-- sum_divCardHundredEightyNinth_prime_pow_const_arm1Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_pow_const_arm1Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 189) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_prime_pow_const_filter_Ioc hq

/-- sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm2Only_Ioc. -/
theorem sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 188) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_filter_Ioc

/-- sum_divCardHundredEightyNinth_prime_arm2Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L).Prime) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 784637716923335095479473677900958302012794430558004314112 * (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_divCardHundredEightyNinth_prime_filter_Ioc h

/-- card_le_sum_divCardHundredEightyNinth_arm2Only_Ioc. -/
theorem card_le_sum_divCardHundredEightyNinth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 1 ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 :=
  card_le_sum_divCardHundredEightyNinth_filter_Ioc h

/-- sum_divCardHundredEightyNinth_le_card_mul_arm2Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189 ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_divCardHundredEightyNinth_le_card_mul_filter_Ioc h

/-- sum_divCardHundredEightyNinth_two_pow_arm2Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ (f L))).card ^ 189) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_filter_Ioc

/-- sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm2Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (∑ d ∈ Nat.divisors (f L), d) ^ 189 :=
  sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_filter_Ioc

/-- sum_divCardHundredEightyNinth_two_pow_const_arm2Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_two_pow_const_arm2Only_Ioc {r J K c : ℕ} :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (2 ^ c)).card ^ 189) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_two_pow_const_filter_Ioc

/-- sum_divCardHundredEightyNinth_eq_zero_arm2Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_eq_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L = 0) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (f L)).card ^ 189) = 0 :=
  sum_divCardHundredEightyNinth_eq_zero_filter_Ioc h

/-- sum_divCardHundredEightyNinth_prime_pow_const_arm2Only_Ioc. -/
theorem sum_divCardHundredEightyNinth_prime_pow_const_arm2Only_Ioc {r J K q c : ℕ} (hq : q.Prime) :
    (∑ _L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.divisors (q ^ c)).card ^ 189) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * (c + 1) ^ 189 :=
  sum_divCardHundredEightyNinth_prime_pow_const_filter_Ioc hq


end B17SlopeTests

#print axioms B17SlopeTests.sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardHundredEightyNinth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_filter_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_eq_zero_filter_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_pow_const_filter_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardHundredEightyNinth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_eq_zero_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_pow_const_arm1_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardHundredEightyNinth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_eq_zero_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_pow_const_arm2_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_either_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_either_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardHundredEightyNinth_either_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_either_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_eq_zero_either_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_pow_const_either_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_both_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_both_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardHundredEightyNinth_both_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_both_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_eq_zero_both_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_pow_const_both_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardHundredEightyNinth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_neither_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_eq_zero_neither_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_pow_const_neither_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardHundredEightyNinth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_eq_zero_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_pow_const_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardHundredEightyNinth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_eq_zero_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_pow_const_arm1Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyEighth_le_sum_divCardHundredEightyNinth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_divCardHundredEightyNinth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_le_sum_divisors_hundred_eighty_ninth_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_two_pow_const_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_eq_zero_arm2Only_Ioc

#print axioms B17SlopeTests.sum_divCardHundredEightyNinth_prime_pow_const_arm2Only_Ioc
