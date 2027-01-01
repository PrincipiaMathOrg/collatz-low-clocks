import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumFibonacci

/-!
# B17 slope tests: division and modulus sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial,
factorial and Fibonacci algebra of arbitrary nonnegative
weights over each arm phase in a horizon window.  Here are
the division/modulus identities: the summed division
algorithm, the remainder sum strictly below cardinality
times the divisor on a nonempty phase, the quotient and
remainder sums dominated by the weight sum, quotient
monotonicity, vanishing remainders under pointwise
divisibility, idempotence of the remainder, and subadditivity
of remainder and quotient sums.  Weights `f g` and divisor
`c` are arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: the division algorithm summed over a phase. -/
theorem sum_eq_mul_div_add_mod_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) =
      c * (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L / c) +
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L % c := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  exact (Nat.div_add_mod (f L) c).symm

/-- Generic: a remainder sum over a nonempty phase is
strictly below cardinality times the divisor. -/
theorem sum_mod_lt_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ}
    (hc : 0 < c)
    (h : (Finset.filter p (Finset.Ioc J K)).Nonempty) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L % c) <
      (Finset.filter p (Finset.Ioc J K)).card * c := by
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_lt_sum_of_nonempty h
  intro L _
  exact Nat.mod_lt _ hc

/-- Generic: the scaled quotient sum is dominated by the
weight sum over a phase. -/
theorem mul_sum_div_le_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    c * (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L / c) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  have h := sum_eq_mul_div_add_mod_filter_Ioc
    (p := p) (J := J) (K := K) (c := c) (f := f)
  omega

/-- Generic: a remainder sum is dominated by the weight
sum over a phase. -/
theorem sum_mod_le_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L % c) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  apply Finset.sum_le_sum
  intro L _
  exact Nat.mod_le _ _

/-- Generic: quotient sums are monotone in the weight. -/
theorem sum_div_mono_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L / c) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        g L / c := by
  apply Finset.sum_le_sum
  intro L hL
  exact Nat.div_le_div_right (h L hL)

/-- Generic: remainders vanish under pointwise
divisibility over a phase. -/
theorem sum_mod_eq_zero_of_dvd_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), c ∣ f L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L % c) = 0 := by
  apply Finset.sum_eq_zero
  intro L hL
  exact Nat.mod_eq_zero_of_dvd (h L hL)

/-- Generic: the remainder is idempotent, summed over a
phase. -/
theorem sum_mod_mod_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L % c) % c) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L % c := by
  apply Finset.sum_congr rfl
  intro L _
  exact Nat.mod_mod _ _

/-- Generic: remainder sums are subadditive over a
phase. -/
theorem sum_add_mod_le_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L + g L) % c) ≤
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L % c) +
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        g L % c := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro L _
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · rw [Nat.add_mod]
    exact Nat.mod_le _ _

/-- Generic: quotient sums are subadditive up to the
cardinality over a phase. -/
theorem sum_add_div_le_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L + g L) / c) ≤
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L / c) +
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        g L / c) +
      (Finset.filter p (Finset.Ioc J K)).card := by
  rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro L _
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · by_contra h
    push Not at h
    have hmul := Nat.mul_le_mul_left c h
    simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
    have ha := Nat.div_add_mod (f L) c
    have hb := Nat.div_add_mod (g L) c
    have hab := Nat.div_add_mod (f L + g L) c
    have hma := Nat.mod_lt (f L) hc
    have hmb := Nat.mod_lt (g L) hc
    omega


/-- sum_eq_mul_div_add_mod_arm1_Ioc. -/
theorem sum_eq_mul_div_add_mod_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) = c * (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L / c) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_eq_mul_div_add_mod_filter_Ioc

/-- sum_mod_lt_card_mul_arm1_Ioc. -/
theorem sum_mod_lt_card_mul_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) (h : (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L % c) < (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_mod_lt_card_mul_filter_Ioc hc h

/-- mul_sum_div_le_arm1_Ioc. -/
theorem mul_sum_div_le_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    c * (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  mul_sum_div_le_filter_Ioc

/-- sum_mod_le_arm1_Ioc. -/
theorem sum_mod_le_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L % c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mod_le_filter_Ioc

/-- sum_div_mono_arm1_Ioc. -/
theorem sum_div_mono_arm1_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L / c :=
  sum_div_mono_filter_Ioc h

/-- sum_mod_eq_zero_of_dvd_arm1_Ioc. -/
theorem sum_mod_eq_zero_of_dvd_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), c ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L % c) = 0 :=
  sum_mod_eq_zero_of_dvd_filter_Ioc h

/-- sum_mod_mod_arm1_Ioc. -/
theorem sum_mod_mod_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L % c) % c) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_mod_mod_filter_Ioc

/-- sum_add_mod_le_arm1_Ioc. -/
theorem sum_add_mod_le_arm1_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + g L) % c) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L % c) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L % c :=
  sum_add_mod_le_filter_Ioc

/-- sum_add_div_le_arm1_Ioc. -/
theorem sum_add_div_le_arm1_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + g L) / c) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L / c) + (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L / c) + (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_add_div_le_filter_Ioc

/-- sum_eq_mul_div_add_mod_arm2_Ioc. -/
theorem sum_eq_mul_div_add_mod_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) = c * (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L / c) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_eq_mul_div_add_mod_filter_Ioc

/-- sum_mod_lt_card_mul_arm2_Ioc. -/
theorem sum_mod_lt_card_mul_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) (h : (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L % c) < (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_mod_lt_card_mul_filter_Ioc hc h

/-- mul_sum_div_le_arm2_Ioc. -/
theorem mul_sum_div_le_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    c * (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  mul_sum_div_le_filter_Ioc

/-- sum_mod_le_arm2_Ioc. -/
theorem sum_mod_le_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L % c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mod_le_filter_Ioc

/-- sum_div_mono_arm2_Ioc. -/
theorem sum_div_mono_arm2_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L / c :=
  sum_div_mono_filter_Ioc h

/-- sum_mod_eq_zero_of_dvd_arm2_Ioc. -/
theorem sum_mod_eq_zero_of_dvd_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), c ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L % c) = 0 :=
  sum_mod_eq_zero_of_dvd_filter_Ioc h

/-- sum_mod_mod_arm2_Ioc. -/
theorem sum_mod_mod_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L % c) % c) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_mod_mod_filter_Ioc

/-- sum_add_mod_le_arm2_Ioc. -/
theorem sum_add_mod_le_arm2_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + g L) % c) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L % c) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L % c :=
  sum_add_mod_le_filter_Ioc

/-- sum_add_div_le_arm2_Ioc. -/
theorem sum_add_div_le_arm2_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + g L) / c) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L / c) + (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L / c) + (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_add_div_le_filter_Ioc

/-- sum_eq_mul_div_add_mod_either_Ioc. -/
theorem sum_eq_mul_div_add_mod_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) = c * (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L / c) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_eq_mul_div_add_mod_filter_Ioc

/-- sum_mod_lt_card_mul_either_Ioc. -/
theorem sum_mod_lt_card_mul_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) (h : (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L % c) < (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_mod_lt_card_mul_filter_Ioc hc h

/-- mul_sum_div_le_either_Ioc. -/
theorem mul_sum_div_le_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    c * (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  mul_sum_div_le_filter_Ioc

/-- sum_mod_le_either_Ioc. -/
theorem sum_mod_le_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L % c) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mod_le_filter_Ioc

/-- sum_div_mono_either_Ioc. -/
theorem sum_div_mono_either_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L / c :=
  sum_div_mono_filter_Ioc h

/-- sum_mod_eq_zero_of_dvd_either_Ioc. -/
theorem sum_mod_eq_zero_of_dvd_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), c ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L % c) = 0 :=
  sum_mod_eq_zero_of_dvd_filter_Ioc h

/-- sum_mod_mod_either_Ioc. -/
theorem sum_mod_mod_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L % c) % c) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_mod_mod_filter_Ioc

/-- sum_add_mod_le_either_Ioc. -/
theorem sum_add_mod_le_either_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + g L) % c) ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L % c) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L % c :=
  sum_add_mod_le_filter_Ioc

/-- sum_add_div_le_either_Ioc. -/
theorem sum_add_div_le_either_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + g L) / c) ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L / c) + (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L / c) + (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_add_div_le_filter_Ioc

/-- sum_eq_mul_div_add_mod_both_Ioc. -/
theorem sum_eq_mul_div_add_mod_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) = c * (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L / c) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_eq_mul_div_add_mod_filter_Ioc

/-- sum_mod_lt_card_mul_both_Ioc. -/
theorem sum_mod_lt_card_mul_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) (h : (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L % c) < (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_mod_lt_card_mul_filter_Ioc hc h

/-- mul_sum_div_le_both_Ioc. -/
theorem mul_sum_div_le_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    c * (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  mul_sum_div_le_filter_Ioc

/-- sum_mod_le_both_Ioc. -/
theorem sum_mod_le_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L % c) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mod_le_filter_Ioc

/-- sum_div_mono_both_Ioc. -/
theorem sum_div_mono_both_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L / c :=
  sum_div_mono_filter_Ioc h

/-- sum_mod_eq_zero_of_dvd_both_Ioc. -/
theorem sum_mod_eq_zero_of_dvd_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), c ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L % c) = 0 :=
  sum_mod_eq_zero_of_dvd_filter_Ioc h

/-- sum_mod_mod_both_Ioc. -/
theorem sum_mod_mod_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L % c) % c) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_mod_mod_filter_Ioc

/-- sum_add_mod_le_both_Ioc. -/
theorem sum_add_mod_le_both_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + g L) % c) ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L % c) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L % c :=
  sum_add_mod_le_filter_Ioc

/-- sum_add_div_le_both_Ioc. -/
theorem sum_add_div_le_both_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + g L) / c) ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L / c) + (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L / c) + (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_add_div_le_filter_Ioc

/-- sum_eq_mul_div_add_mod_neither_Ioc. -/
theorem sum_eq_mul_div_add_mod_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) = c * (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L / c) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_eq_mul_div_add_mod_filter_Ioc

/-- sum_mod_lt_card_mul_neither_Ioc. -/
theorem sum_mod_lt_card_mul_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) (h : (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L % c) < (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_mod_lt_card_mul_filter_Ioc hc h

/-- mul_sum_div_le_neither_Ioc. -/
theorem mul_sum_div_le_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    c * (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  mul_sum_div_le_filter_Ioc

/-- sum_mod_le_neither_Ioc. -/
theorem sum_mod_le_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L % c) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mod_le_filter_Ioc

/-- sum_div_mono_neither_Ioc. -/
theorem sum_div_mono_neither_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L / c :=
  sum_div_mono_filter_Ioc h

/-- sum_mod_eq_zero_of_dvd_neither_Ioc. -/
theorem sum_mod_eq_zero_of_dvd_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), c ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L % c) = 0 :=
  sum_mod_eq_zero_of_dvd_filter_Ioc h

/-- sum_mod_mod_neither_Ioc. -/
theorem sum_mod_mod_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L % c) % c) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_mod_mod_filter_Ioc

/-- sum_add_mod_le_neither_Ioc. -/
theorem sum_add_mod_le_neither_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + g L) % c) ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L % c) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L % c :=
  sum_add_mod_le_filter_Ioc

/-- sum_add_div_le_neither_Ioc. -/
theorem sum_add_div_le_neither_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + g L) / c) ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L / c) + (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L / c) + (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_add_div_le_filter_Ioc

/-- sum_eq_mul_div_add_mod_exactlyOne_Ioc. -/
theorem sum_eq_mul_div_add_mod_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) = c * (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L / c) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_eq_mul_div_add_mod_filter_Ioc

/-- sum_mod_lt_card_mul_exactlyOne_Ioc. -/
theorem sum_mod_lt_card_mul_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) (h : (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L % c) < (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_mod_lt_card_mul_filter_Ioc hc h

/-- mul_sum_div_le_exactlyOne_Ioc. -/
theorem mul_sum_div_le_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    c * (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  mul_sum_div_le_filter_Ioc

/-- sum_mod_le_exactlyOne_Ioc. -/
theorem sum_mod_le_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L % c) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mod_le_filter_Ioc

/-- sum_div_mono_exactlyOne_Ioc. -/
theorem sum_div_mono_exactlyOne_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L / c :=
  sum_div_mono_filter_Ioc h

/-- sum_mod_eq_zero_of_dvd_exactlyOne_Ioc. -/
theorem sum_mod_eq_zero_of_dvd_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), c ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L % c) = 0 :=
  sum_mod_eq_zero_of_dvd_filter_Ioc h

/-- sum_mod_mod_exactlyOne_Ioc. -/
theorem sum_mod_mod_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L % c) % c) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_mod_mod_filter_Ioc

/-- sum_add_mod_le_exactlyOne_Ioc. -/
theorem sum_add_mod_le_exactlyOne_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + g L) % c) ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L % c) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L % c :=
  sum_add_mod_le_filter_Ioc

/-- sum_add_div_le_exactlyOne_Ioc. -/
theorem sum_add_div_le_exactlyOne_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + g L) / c) ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L / c) + (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L / c) + (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_add_div_le_filter_Ioc

/-- sum_eq_mul_div_add_mod_arm1Only_Ioc. -/
theorem sum_eq_mul_div_add_mod_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) = c * (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L / c) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_eq_mul_div_add_mod_filter_Ioc

/-- sum_mod_lt_card_mul_arm1Only_Ioc. -/
theorem sum_mod_lt_card_mul_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) (h : (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L % c) < (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_mod_lt_card_mul_filter_Ioc hc h

/-- mul_sum_div_le_arm1Only_Ioc. -/
theorem mul_sum_div_le_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    c * (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  mul_sum_div_le_filter_Ioc

/-- sum_mod_le_arm1Only_Ioc. -/
theorem sum_mod_le_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L % c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mod_le_filter_Ioc

/-- sum_div_mono_arm1Only_Ioc. -/
theorem sum_div_mono_arm1Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L / c :=
  sum_div_mono_filter_Ioc h

/-- sum_mod_eq_zero_of_dvd_arm1Only_Ioc. -/
theorem sum_mod_eq_zero_of_dvd_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), c ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L % c) = 0 :=
  sum_mod_eq_zero_of_dvd_filter_Ioc h

/-- sum_mod_mod_arm1Only_Ioc. -/
theorem sum_mod_mod_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L % c) % c) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_mod_mod_filter_Ioc

/-- sum_add_mod_le_arm1Only_Ioc. -/
theorem sum_add_mod_le_arm1Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + g L) % c) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L % c) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L % c :=
  sum_add_mod_le_filter_Ioc

/-- sum_add_div_le_arm1Only_Ioc. -/
theorem sum_add_div_le_arm1Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + g L) / c) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L / c) + (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L / c) + (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_add_div_le_filter_Ioc

/-- sum_eq_mul_div_add_mod_arm2Only_Ioc. -/
theorem sum_eq_mul_div_add_mod_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) = c * (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L / c) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_eq_mul_div_add_mod_filter_Ioc

/-- sum_mod_lt_card_mul_arm2Only_Ioc. -/
theorem sum_mod_lt_card_mul_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (hc : 0 < c) (h : (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L % c) < (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * c :=
  sum_mod_lt_card_mul_filter_Ioc hc h

/-- mul_sum_div_le_arm2Only_Ioc. -/
theorem mul_sum_div_le_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    c * (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  mul_sum_div_le_filter_Ioc

/-- sum_mod_le_arm2Only_Ioc. -/
theorem sum_mod_le_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L % c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mod_le_filter_Ioc

/-- sum_div_mono_arm2Only_Ioc. -/
theorem sum_div_mono_arm2Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L / c) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L / c :=
  sum_div_mono_filter_Ioc h

/-- sum_mod_eq_zero_of_dvd_arm2Only_Ioc. -/
theorem sum_mod_eq_zero_of_dvd_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), c ∣ f L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L % c) = 0 :=
  sum_mod_eq_zero_of_dvd_filter_Ioc h

/-- sum_mod_mod_arm2Only_Ioc. -/
theorem sum_mod_mod_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L % c) % c) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L % c :=
  sum_mod_mod_filter_Ioc

/-- sum_add_mod_le_arm2Only_Ioc. -/
theorem sum_add_mod_le_arm2Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + g L) % c) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L % c) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L % c :=
  sum_add_mod_le_filter_Ioc

/-- sum_add_div_le_arm2Only_Ioc. -/
theorem sum_add_div_le_arm2Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + g L) / c) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L / c) + (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L / c) + (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_add_div_le_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_eq_mul_div_add_mod_filter_Ioc

#print axioms B17SlopeTests.sum_mod_lt_card_mul_filter_Ioc

#print axioms B17SlopeTests.mul_sum_div_le_filter_Ioc

#print axioms B17SlopeTests.sum_mod_le_filter_Ioc

#print axioms B17SlopeTests.sum_div_mono_filter_Ioc

#print axioms B17SlopeTests.sum_mod_eq_zero_of_dvd_filter_Ioc

#print axioms B17SlopeTests.sum_mod_mod_filter_Ioc

#print axioms B17SlopeTests.sum_add_mod_le_filter_Ioc

#print axioms B17SlopeTests.sum_add_div_le_filter_Ioc

#print axioms B17SlopeTests.sum_eq_mul_div_add_mod_arm1_Ioc

#print axioms B17SlopeTests.sum_mod_lt_card_mul_arm1_Ioc

#print axioms B17SlopeTests.mul_sum_div_le_arm1_Ioc

#print axioms B17SlopeTests.sum_mod_le_arm1_Ioc

#print axioms B17SlopeTests.sum_div_mono_arm1_Ioc

#print axioms B17SlopeTests.sum_mod_eq_zero_of_dvd_arm1_Ioc

#print axioms B17SlopeTests.sum_mod_mod_arm1_Ioc

#print axioms B17SlopeTests.sum_add_mod_le_arm1_Ioc

#print axioms B17SlopeTests.sum_add_div_le_arm1_Ioc

#print axioms B17SlopeTests.sum_eq_mul_div_add_mod_arm2_Ioc

#print axioms B17SlopeTests.sum_mod_lt_card_mul_arm2_Ioc

#print axioms B17SlopeTests.mul_sum_div_le_arm2_Ioc

#print axioms B17SlopeTests.sum_mod_le_arm2_Ioc

#print axioms B17SlopeTests.sum_div_mono_arm2_Ioc

#print axioms B17SlopeTests.sum_mod_eq_zero_of_dvd_arm2_Ioc

#print axioms B17SlopeTests.sum_mod_mod_arm2_Ioc

#print axioms B17SlopeTests.sum_add_mod_le_arm2_Ioc

#print axioms B17SlopeTests.sum_add_div_le_arm2_Ioc

#print axioms B17SlopeTests.sum_eq_mul_div_add_mod_either_Ioc

#print axioms B17SlopeTests.sum_mod_lt_card_mul_either_Ioc

#print axioms B17SlopeTests.mul_sum_div_le_either_Ioc

#print axioms B17SlopeTests.sum_mod_le_either_Ioc

#print axioms B17SlopeTests.sum_div_mono_either_Ioc

#print axioms B17SlopeTests.sum_mod_eq_zero_of_dvd_either_Ioc

#print axioms B17SlopeTests.sum_mod_mod_either_Ioc

#print axioms B17SlopeTests.sum_add_mod_le_either_Ioc

#print axioms B17SlopeTests.sum_add_div_le_either_Ioc

#print axioms B17SlopeTests.sum_eq_mul_div_add_mod_both_Ioc

#print axioms B17SlopeTests.sum_mod_lt_card_mul_both_Ioc

#print axioms B17SlopeTests.mul_sum_div_le_both_Ioc

#print axioms B17SlopeTests.sum_mod_le_both_Ioc

#print axioms B17SlopeTests.sum_div_mono_both_Ioc

#print axioms B17SlopeTests.sum_mod_eq_zero_of_dvd_both_Ioc

#print axioms B17SlopeTests.sum_mod_mod_both_Ioc

#print axioms B17SlopeTests.sum_add_mod_le_both_Ioc

#print axioms B17SlopeTests.sum_add_div_le_both_Ioc

#print axioms B17SlopeTests.sum_eq_mul_div_add_mod_neither_Ioc

#print axioms B17SlopeTests.sum_mod_lt_card_mul_neither_Ioc

#print axioms B17SlopeTests.mul_sum_div_le_neither_Ioc

#print axioms B17SlopeTests.sum_mod_le_neither_Ioc

#print axioms B17SlopeTests.sum_div_mono_neither_Ioc

#print axioms B17SlopeTests.sum_mod_eq_zero_of_dvd_neither_Ioc

#print axioms B17SlopeTests.sum_mod_mod_neither_Ioc

#print axioms B17SlopeTests.sum_add_mod_le_neither_Ioc

#print axioms B17SlopeTests.sum_add_div_le_neither_Ioc

#print axioms B17SlopeTests.sum_eq_mul_div_add_mod_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_mod_lt_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.mul_sum_div_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_mod_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_div_mono_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_mod_eq_zero_of_dvd_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_mod_mod_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_add_mod_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_add_div_le_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_eq_mul_div_add_mod_arm1Only_Ioc

#print axioms B17SlopeTests.sum_mod_lt_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.mul_sum_div_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_mod_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_div_mono_arm1Only_Ioc

#print axioms B17SlopeTests.sum_mod_eq_zero_of_dvd_arm1Only_Ioc

#print axioms B17SlopeTests.sum_mod_mod_arm1Only_Ioc

#print axioms B17SlopeTests.sum_add_mod_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_add_div_le_arm1Only_Ioc

#print axioms B17SlopeTests.sum_eq_mul_div_add_mod_arm2Only_Ioc

#print axioms B17SlopeTests.sum_mod_lt_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.mul_sum_div_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_mod_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_div_mono_arm2Only_Ioc

#print axioms B17SlopeTests.sum_mod_eq_zero_of_dvd_arm2Only_Ioc

#print axioms B17SlopeTests.sum_mod_mod_arm2Only_Ioc

#print axioms B17SlopeTests.sum_add_mod_le_arm2Only_Ioc

#print axioms B17SlopeTests.sum_add_div_le_arm2Only_Ioc
