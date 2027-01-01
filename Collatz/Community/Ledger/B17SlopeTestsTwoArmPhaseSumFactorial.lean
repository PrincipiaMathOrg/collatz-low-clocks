import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumBinomialConv

/-!
# B17 slope tests: factorial sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial
row and binomial convolution/absorption algebra of arbitrary
nonnegative weights over each arm phase in a horizon window.
Here are the factorial identities: successor splitting
`(f L + 1)! = (f L + 1) * (f L)!` and its additive form,
cardinality dominated by the factorial sum, the factorial sum
dominated by cardinality times a bound factorial, pointwise
monotonicity, positivity on a nonempty phase, additivity and
constant scaling, and `2 ^ (f L)` dominated by
`(f L + 1)!`.  Weights `f g`, bound `M` and constant `c` are
arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: factorial successor summed over a phase. -/
theorem sum_factorial_succ_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (f L + 1)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f L + 1) * Nat.factorial (f L) := by
  apply Finset.sum_congr rfl
  intro L _
  exact Nat.factorial_succ (f L)

/-- Generic: factorial successor split additively over a phase. -/
theorem sum_factorial_succ_eq_add_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (f L + 1)) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (f L)) +
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        f L * Nat.factorial (f L) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  rw [Nat.factorial_succ]
  ring

/-- Generic: cardinality is dominated by a factorial sum. -/
theorem card_le_sum_factorial_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (f L) := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro L _
  exact Nat.factorial_pos (f L)

/-- Generic: a factorial sum is dominated by cardinality
times a bound factorial. -/
theorem sum_factorial_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card *
        Nat.factorial M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.factorial (f L)) ≤
        ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.factorial M := by
        apply Finset.sum_le_sum
        intro L hL
        exact Nat.factorial_le (h L hL)
    _ = (Finset.filter p (Finset.Ioc J K)).card *
          Nat.factorial M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: factorial sums are monotone in the weight. -/
theorem sum_factorial_mono_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (g L) := by
  apply Finset.sum_le_sum
  intro L hL
  exact Nat.factorial_le (h L hL)

/-- Generic: a factorial sum over a nonempty phase is positive. -/
theorem sum_factorial_pos_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter p (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (f L) := by
  apply Finset.sum_pos _ h
  intro L _
  exact Nat.factorial_pos (f L)

/-- Generic: factorial sums add over a phase. -/
theorem sum_add_factorial_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.factorial (f L) + Nat.factorial (g L))) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (f L)) +
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (g L) :=
  Finset.sum_add_distrib

/-- Generic: constant scaling of a factorial sum. -/
theorem sum_const_mul_factorial_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        c * Nat.factorial (f L)) =
      c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (f L) := by
  rw [Finset.mul_sum]

/-- Generic: powers of two are dominated by successor
factorials summed over a phase. -/
theorem sum_two_pow_le_factorial_succ_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), 2 ^ (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.factorial (f L + 1) := by
  have key : ∀ n : ℕ, 2 ^ n ≤ Nat.factorial (n + 1) := by
    intro n
    induction n with
    | zero => norm_num [Nat.factorial]
    | succ n ih =>
      calc 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
        _ ≤ (n + 2) * Nat.factorial (n + 1) :=
            Nat.mul_le_mul (by omega) ih
        _ = Nat.factorial (n + 1 + 1) := by
            rw [Nat.factorial_succ (n + 1)]
  apply Finset.sum_le_sum
  intro L _
  exact key (f L)


/-- sum_factorial_succ_arm1_Ioc. -/
theorem sum_factorial_succ_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + 1) * Nat.factorial (f L) :=
  sum_factorial_succ_filter_Ioc

/-- sum_factorial_succ_eq_add_arm1_Ioc. -/
theorem sum_factorial_succ_eq_add_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * Nat.factorial (f L) :=
  sum_factorial_succ_eq_add_filter_Ioc

/-- card_le_sum_factorial_arm1_Ioc. -/
theorem card_le_sum_factorial_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  card_le_sum_factorial_filter_Ioc

/-- sum_factorial_le_card_mul_arm1_Ioc. -/
theorem sum_factorial_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * Nat.factorial M :=
  sum_factorial_le_card_mul_filter_Ioc h

/-- sum_factorial_mono_arm1_Ioc. -/
theorem sum_factorial_mono_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_factorial_mono_filter_Ioc h

/-- sum_factorial_pos_arm1_Ioc. -/
theorem sum_factorial_pos_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_factorial_pos_filter_Ioc h

/-- sum_add_factorial_arm1_Ioc. -/
theorem sum_add_factorial_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.factorial (f L) + Nat.factorial (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_add_factorial_filter_Ioc

/-- sum_const_mul_factorial_arm1_Ioc. -/
theorem sum_const_mul_factorial_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), c * Nat.factorial (f L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_const_mul_factorial_filter_Ioc

/-- sum_two_pow_le_factorial_succ_arm1_Ioc. -/
theorem sum_two_pow_le_factorial_succ_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1) :=
  sum_two_pow_le_factorial_succ_filter_Ioc

/-- sum_factorial_succ_arm2_Ioc. -/
theorem sum_factorial_succ_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + 1) * Nat.factorial (f L) :=
  sum_factorial_succ_filter_Ioc

/-- sum_factorial_succ_eq_add_arm2_Ioc. -/
theorem sum_factorial_succ_eq_add_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * Nat.factorial (f L) :=
  sum_factorial_succ_eq_add_filter_Ioc

/-- card_le_sum_factorial_arm2_Ioc. -/
theorem card_le_sum_factorial_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  card_le_sum_factorial_filter_Ioc

/-- sum_factorial_le_card_mul_arm2_Ioc. -/
theorem sum_factorial_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * Nat.factorial M :=
  sum_factorial_le_card_mul_filter_Ioc h

/-- sum_factorial_mono_arm2_Ioc. -/
theorem sum_factorial_mono_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_factorial_mono_filter_Ioc h

/-- sum_factorial_pos_arm2_Ioc. -/
theorem sum_factorial_pos_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_factorial_pos_filter_Ioc h

/-- sum_add_factorial_arm2_Ioc. -/
theorem sum_add_factorial_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.factorial (f L) + Nat.factorial (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_add_factorial_filter_Ioc

/-- sum_const_mul_factorial_arm2_Ioc. -/
theorem sum_const_mul_factorial_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), c * Nat.factorial (f L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_const_mul_factorial_filter_Ioc

/-- sum_two_pow_le_factorial_succ_arm2_Ioc. -/
theorem sum_two_pow_le_factorial_succ_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1) :=
  sum_two_pow_le_factorial_succ_filter_Ioc

/-- sum_factorial_succ_either_Ioc. -/
theorem sum_factorial_succ_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) * Nat.factorial (f L) :=
  sum_factorial_succ_filter_Ioc

/-- sum_factorial_succ_eq_add_either_Ioc. -/
theorem sum_factorial_succ_eq_add_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * Nat.factorial (f L) :=
  sum_factorial_succ_eq_add_filter_Ioc

/-- card_le_sum_factorial_either_Ioc. -/
theorem card_le_sum_factorial_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  card_le_sum_factorial_filter_Ioc

/-- sum_factorial_le_card_mul_either_Ioc. -/
theorem sum_factorial_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * Nat.factorial M :=
  sum_factorial_le_card_mul_filter_Ioc h

/-- sum_factorial_mono_either_Ioc. -/
theorem sum_factorial_mono_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_factorial_mono_filter_Ioc h

/-- sum_factorial_pos_either_Ioc. -/
theorem sum_factorial_pos_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_factorial_pos_filter_Ioc h

/-- sum_add_factorial_either_Ioc. -/
theorem sum_add_factorial_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.factorial (f L) + Nat.factorial (g L))) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_add_factorial_filter_Ioc

/-- sum_const_mul_factorial_either_Ioc. -/
theorem sum_const_mul_factorial_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), c * Nat.factorial (f L)) = c * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_const_mul_factorial_filter_Ioc

/-- sum_two_pow_le_factorial_succ_either_Ioc. -/
theorem sum_two_pow_le_factorial_succ_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1) :=
  sum_two_pow_le_factorial_succ_filter_Ioc

/-- sum_factorial_succ_both_Ioc. -/
theorem sum_factorial_succ_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + 1) * Nat.factorial (f L) :=
  sum_factorial_succ_filter_Ioc

/-- sum_factorial_succ_eq_add_both_Ioc. -/
theorem sum_factorial_succ_eq_add_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * Nat.factorial (f L) :=
  sum_factorial_succ_eq_add_filter_Ioc

/-- card_le_sum_factorial_both_Ioc. -/
theorem card_le_sum_factorial_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  card_le_sum_factorial_filter_Ioc

/-- sum_factorial_le_card_mul_both_Ioc. -/
theorem sum_factorial_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * Nat.factorial M :=
  sum_factorial_le_card_mul_filter_Ioc h

/-- sum_factorial_mono_both_Ioc. -/
theorem sum_factorial_mono_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_factorial_mono_filter_Ioc h

/-- sum_factorial_pos_both_Ioc. -/
theorem sum_factorial_pos_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_factorial_pos_filter_Ioc h

/-- sum_add_factorial_both_Ioc. -/
theorem sum_add_factorial_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.factorial (f L) + Nat.factorial (g L))) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_add_factorial_filter_Ioc

/-- sum_const_mul_factorial_both_Ioc. -/
theorem sum_const_mul_factorial_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), c * Nat.factorial (f L)) = c * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_const_mul_factorial_filter_Ioc

/-- sum_two_pow_le_factorial_succ_both_Ioc. -/
theorem sum_two_pow_le_factorial_succ_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1) :=
  sum_two_pow_le_factorial_succ_filter_Ioc

/-- sum_factorial_succ_neither_Ioc. -/
theorem sum_factorial_succ_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + 1) * Nat.factorial (f L) :=
  sum_factorial_succ_filter_Ioc

/-- sum_factorial_succ_eq_add_neither_Ioc. -/
theorem sum_factorial_succ_eq_add_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * Nat.factorial (f L) :=
  sum_factorial_succ_eq_add_filter_Ioc

/-- card_le_sum_factorial_neither_Ioc. -/
theorem card_le_sum_factorial_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  card_le_sum_factorial_filter_Ioc

/-- sum_factorial_le_card_mul_neither_Ioc. -/
theorem sum_factorial_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * Nat.factorial M :=
  sum_factorial_le_card_mul_filter_Ioc h

/-- sum_factorial_mono_neither_Ioc. -/
theorem sum_factorial_mono_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_factorial_mono_filter_Ioc h

/-- sum_factorial_pos_neither_Ioc. -/
theorem sum_factorial_pos_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_factorial_pos_filter_Ioc h

/-- sum_add_factorial_neither_Ioc. -/
theorem sum_add_factorial_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.factorial (f L) + Nat.factorial (g L))) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_add_factorial_filter_Ioc

/-- sum_const_mul_factorial_neither_Ioc. -/
theorem sum_const_mul_factorial_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), c * Nat.factorial (f L)) = c * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_const_mul_factorial_filter_Ioc

/-- sum_two_pow_le_factorial_succ_neither_Ioc. -/
theorem sum_two_pow_le_factorial_succ_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1) :=
  sum_two_pow_le_factorial_succ_filter_Ioc

/-- sum_factorial_succ_exactlyOne_Ioc. -/
theorem sum_factorial_succ_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + 1) * Nat.factorial (f L) :=
  sum_factorial_succ_filter_Ioc

/-- sum_factorial_succ_eq_add_exactlyOne_Ioc. -/
theorem sum_factorial_succ_eq_add_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * Nat.factorial (f L) :=
  sum_factorial_succ_eq_add_filter_Ioc

/-- card_le_sum_factorial_exactlyOne_Ioc. -/
theorem card_le_sum_factorial_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  card_le_sum_factorial_filter_Ioc

/-- sum_factorial_le_card_mul_exactlyOne_Ioc. -/
theorem sum_factorial_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * Nat.factorial M :=
  sum_factorial_le_card_mul_filter_Ioc h

/-- sum_factorial_mono_exactlyOne_Ioc. -/
theorem sum_factorial_mono_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_factorial_mono_filter_Ioc h

/-- sum_factorial_pos_exactlyOne_Ioc. -/
theorem sum_factorial_pos_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_factorial_pos_filter_Ioc h

/-- sum_add_factorial_exactlyOne_Ioc. -/
theorem sum_add_factorial_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.factorial (f L) + Nat.factorial (g L))) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_add_factorial_filter_Ioc

/-- sum_const_mul_factorial_exactlyOne_Ioc. -/
theorem sum_const_mul_factorial_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), c * Nat.factorial (f L)) = c * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_const_mul_factorial_filter_Ioc

/-- sum_two_pow_le_factorial_succ_exactlyOne_Ioc. -/
theorem sum_two_pow_le_factorial_succ_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1) :=
  sum_two_pow_le_factorial_succ_filter_Ioc

/-- sum_factorial_succ_arm1Only_Ioc. -/
theorem sum_factorial_succ_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) * Nat.factorial (f L) :=
  sum_factorial_succ_filter_Ioc

/-- sum_factorial_succ_eq_add_arm1Only_Ioc. -/
theorem sum_factorial_succ_eq_add_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * Nat.factorial (f L) :=
  sum_factorial_succ_eq_add_filter_Ioc

/-- card_le_sum_factorial_arm1Only_Ioc. -/
theorem card_le_sum_factorial_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  card_le_sum_factorial_filter_Ioc

/-- sum_factorial_le_card_mul_arm1Only_Ioc. -/
theorem sum_factorial_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * Nat.factorial M :=
  sum_factorial_le_card_mul_filter_Ioc h

/-- sum_factorial_mono_arm1Only_Ioc. -/
theorem sum_factorial_mono_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_factorial_mono_filter_Ioc h

/-- sum_factorial_pos_arm1Only_Ioc. -/
theorem sum_factorial_pos_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_factorial_pos_filter_Ioc h

/-- sum_add_factorial_arm1Only_Ioc. -/
theorem sum_add_factorial_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.factorial (f L) + Nat.factorial (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_add_factorial_filter_Ioc

/-- sum_const_mul_factorial_arm1Only_Ioc. -/
theorem sum_const_mul_factorial_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), c * Nat.factorial (f L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_const_mul_factorial_filter_Ioc

/-- sum_two_pow_le_factorial_succ_arm1Only_Ioc. -/
theorem sum_two_pow_le_factorial_succ_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1) :=
  sum_two_pow_le_factorial_succ_filter_Ioc

/-- sum_factorial_succ_arm2Only_Ioc. -/
theorem sum_factorial_succ_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + 1) * Nat.factorial (f L) :=
  sum_factorial_succ_filter_Ioc

/-- sum_factorial_succ_eq_add_arm2Only_Ioc. -/
theorem sum_factorial_succ_eq_add_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1)) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * Nat.factorial (f L) :=
  sum_factorial_succ_eq_add_filter_Ioc

/-- card_le_sum_factorial_arm2Only_Ioc. -/
theorem card_le_sum_factorial_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  card_le_sum_factorial_filter_Ioc

/-- sum_factorial_le_card_mul_arm2Only_Ioc. -/
theorem sum_factorial_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * Nat.factorial M :=
  sum_factorial_le_card_mul_filter_Ioc h

/-- sum_factorial_mono_arm2Only_Ioc. -/
theorem sum_factorial_mono_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_factorial_mono_filter_Ioc h

/-- sum_factorial_pos_arm2Only_Ioc. -/
theorem sum_factorial_pos_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_factorial_pos_filter_Ioc h

/-- sum_add_factorial_arm2Only_Ioc. -/
theorem sum_add_factorial_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.factorial (f L) + Nat.factorial (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (g L) :=
  sum_add_factorial_filter_Ioc

/-- sum_const_mul_factorial_arm2Only_Ioc. -/
theorem sum_const_mul_factorial_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), c * Nat.factorial (f L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L) :=
  sum_const_mul_factorial_filter_Ioc

/-- sum_two_pow_le_factorial_succ_arm2Only_Ioc. -/
theorem sum_two_pow_le_factorial_succ_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.factorial (f L + 1) :=
  sum_two_pow_le_factorial_succ_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_factorial_succ_filter_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_eq_add_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_factorial_filter_Ioc

#print axioms B17SlopeTests.sum_factorial_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_factorial_mono_filter_Ioc

#print axioms B17SlopeTests.sum_factorial_pos_filter_Ioc

#print axioms B17SlopeTests.sum_add_factorial_filter_Ioc

#print axioms B17SlopeTests.sum_const_mul_factorial_filter_Ioc

#print axioms B17SlopeTests.sum_two_pow_le_factorial_succ_filter_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_arm1_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_eq_add_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_factorial_arm1_Ioc

#print axioms B17SlopeTests.sum_factorial_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_factorial_mono_arm1_Ioc

#print axioms B17SlopeTests.sum_factorial_pos_arm1_Ioc

#print axioms B17SlopeTests.sum_add_factorial_arm1_Ioc

#print axioms B17SlopeTests.sum_const_mul_factorial_arm1_Ioc

#print axioms B17SlopeTests.sum_two_pow_le_factorial_succ_arm1_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_arm2_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_eq_add_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_factorial_arm2_Ioc

#print axioms B17SlopeTests.sum_factorial_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_factorial_mono_arm2_Ioc

#print axioms B17SlopeTests.sum_factorial_pos_arm2_Ioc

#print axioms B17SlopeTests.sum_add_factorial_arm2_Ioc

#print axioms B17SlopeTests.sum_const_mul_factorial_arm2_Ioc

#print axioms B17SlopeTests.sum_two_pow_le_factorial_succ_arm2_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_either_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_eq_add_either_Ioc

#print axioms B17SlopeTests.card_le_sum_factorial_either_Ioc

#print axioms B17SlopeTests.sum_factorial_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_factorial_mono_either_Ioc

#print axioms B17SlopeTests.sum_factorial_pos_either_Ioc

#print axioms B17SlopeTests.sum_add_factorial_either_Ioc

#print axioms B17SlopeTests.sum_const_mul_factorial_either_Ioc

#print axioms B17SlopeTests.sum_two_pow_le_factorial_succ_either_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_both_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_eq_add_both_Ioc

#print axioms B17SlopeTests.card_le_sum_factorial_both_Ioc

#print axioms B17SlopeTests.sum_factorial_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_factorial_mono_both_Ioc

#print axioms B17SlopeTests.sum_factorial_pos_both_Ioc

#print axioms B17SlopeTests.sum_add_factorial_both_Ioc

#print axioms B17SlopeTests.sum_const_mul_factorial_both_Ioc

#print axioms B17SlopeTests.sum_two_pow_le_factorial_succ_both_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_neither_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_eq_add_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_factorial_neither_Ioc

#print axioms B17SlopeTests.sum_factorial_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_factorial_mono_neither_Ioc

#print axioms B17SlopeTests.sum_factorial_pos_neither_Ioc

#print axioms B17SlopeTests.sum_add_factorial_neither_Ioc

#print axioms B17SlopeTests.sum_const_mul_factorial_neither_Ioc

#print axioms B17SlopeTests.sum_two_pow_le_factorial_succ_neither_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_eq_add_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_factorial_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_factorial_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_factorial_mono_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_factorial_pos_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_add_factorial_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_const_mul_factorial_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_two_pow_le_factorial_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_arm1Only_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_eq_add_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_factorial_arm1Only_Ioc

#print axioms B17SlopeTests.sum_factorial_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_factorial_mono_arm1Only_Ioc

#print axioms B17SlopeTests.sum_factorial_pos_arm1Only_Ioc

#print axioms B17SlopeTests.sum_add_factorial_arm1Only_Ioc

#print axioms B17SlopeTests.sum_const_mul_factorial_arm1Only_Ioc

#print axioms B17SlopeTests.sum_two_pow_le_factorial_succ_arm1Only_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_arm2Only_Ioc

#print axioms B17SlopeTests.sum_factorial_succ_eq_add_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_factorial_arm2Only_Ioc

#print axioms B17SlopeTests.sum_factorial_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_factorial_mono_arm2Only_Ioc

#print axioms B17SlopeTests.sum_factorial_pos_arm2Only_Ioc

#print axioms B17SlopeTests.sum_add_factorial_arm2Only_Ioc

#print axioms B17SlopeTests.sum_const_mul_factorial_arm2Only_Ioc

#print axioms B17SlopeTests.sum_two_pow_le_factorial_succ_arm2Only_Ioc
