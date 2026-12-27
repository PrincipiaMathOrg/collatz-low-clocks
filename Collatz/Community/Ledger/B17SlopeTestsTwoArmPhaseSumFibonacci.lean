import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumFactorial

/-!
# B17 slope tests: Fibonacci sums over phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance, exponential, binomial
and factorial algebra of arbitrary nonnegative weights over
each arm phase in a horizon window.  Here are the Fibonacci
identities: the two-step recurrence summed over a phase,
cardinality dominated by the successor Fibonacci sum, the
Fibonacci sum dominated by cardinality times a bound
Fibonacci number, pointwise monotonicity, positivity of the
successor sum on a nonempty phase, additivity and constant
scaling, domination by powers of two, and domination by the
successor Fibonacci sum.  Weights `f g`, bound `M` and
constant `c` are arbitrary; this is not another fixed moment.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: Fibonacci recurrence summed over a phase. -/
theorem sum_fib_add_two_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L + 2)) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L + 1)) +
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  rw [Nat.fib_add_two]
  ring

/-- Generic: cardinality is dominated by a successor
Fibonacci sum. -/
theorem card_le_sum_fib_succ_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter p (Finset.Ioc J K)).card ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L + 1) := by
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro L _
  exact Nat.fib_pos.2 (Nat.succ_pos (f L))

/-- Generic: a Fibonacci sum is dominated by cardinality
times a bound Fibonacci number. -/
theorem sum_fib_le_card_mul_filter_Ioc
    {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L)) ≤
      (Finset.filter p (Finset.Ioc J K)).card *
        Nat.fib M := by
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.fib (f L)) ≤
        ∑ _L ∈ (Finset.filter p (Finset.Ioc J K)),
          Nat.fib M := by
        apply Finset.sum_le_sum
        intro L hL
        exact Nat.fib_mono (h L hL)
    _ = (Finset.filter p (Finset.Ioc J K)).card *
          Nat.fib M := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Generic: Fibonacci sums are monotone in the weight. -/
theorem sum_fib_mono_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (g L) := by
  apply Finset.sum_le_sum
  intro L hL
  exact Nat.fib_mono (h L hL)

/-- Generic: a successor Fibonacci sum over a nonempty
phase is positive. -/
theorem sum_fib_succ_pos_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ}
    (h : (Finset.filter p (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L + 1) := by
  apply Finset.sum_pos _ h
  intro L _
  exact Nat.fib_pos.2 (Nat.succ_pos (f L))

/-- Generic: Fibonacci sums add over a phase. -/
theorem sum_add_fib_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (Nat.fib (f L) + Nat.fib (g L))) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L)) +
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (g L) :=
  Finset.sum_add_distrib

/-- Generic: constant scaling of a Fibonacci sum. -/
theorem sum_const_mul_fib_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        c * Nat.fib (f L)) =
      c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L) := by
  rw [Finset.mul_sum]

/-- Generic: Fibonacci sums are dominated by power-of-two
sums over a phase. -/
theorem sum_fib_le_two_pow_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), 2 ^ (f L) := by
  have key : ∀ n : ℕ, Nat.fib n ≤ 2 ^ n ∧
      Nat.fib (n + 1) ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num [Nat.fib]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : Nat.fib (n + 1 + 1) =
          Nat.fib n + Nat.fib (n + 1) := by
        have h := Nat.fib_add_two (n := n)
        rwa [show n + 2 = n + 1 + 1 by ring] at h
      rw [hrec]
      have hpow : (2 : ℕ) ^ (n + 1 + 1) =
          2 ^ n + 2 ^ (n + 1) + 2 ^ n := by
        rw [pow_succ, pow_succ]
        ring
      rw [hpow]
      omega
  apply Finset.sum_le_sum
  intro L _
  exact (key (f L)).1

/-- Generic: a Fibonacci sum is dominated by the successor
Fibonacci sum over a phase. -/
theorem sum_fib_le_sum_fib_succ_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.fib (f L + 1) := by
  apply Finset.sum_le_sum
  intro L _
  exact Nat.fib_mono (Nat.le_succ (f L))


/-- sum_fib_add_two_arm1_Ioc. -/
theorem sum_fib_add_two_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 2)) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1)) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_fib_add_two_filter_Ioc

/-- card_le_sum_fib_succ_arm1_Ioc. -/
theorem card_le_sum_fib_succ_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  card_le_sum_fib_succ_filter_Ioc

/-- sum_fib_le_card_mul_arm1_Ioc. -/
theorem sum_fib_le_card_mul_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * Nat.fib M :=
  sum_fib_le_card_mul_filter_Ioc h

/-- sum_fib_mono_arm1_Ioc. -/
theorem sum_fib_mono_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_fib_mono_filter_Ioc h

/-- sum_fib_succ_pos_arm1_Ioc. -/
theorem sum_fib_succ_pos_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_succ_pos_filter_Ioc h

/-- sum_add_fib_arm1_Ioc. -/
theorem sum_add_fib_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (Nat.fib (f L) + Nat.fib (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_add_fib_filter_Ioc

/-- sum_const_mul_fib_arm1_Ioc. -/
theorem sum_const_mul_fib_arm1_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), c * Nat.fib (f L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_const_mul_fib_filter_Ioc

/-- sum_fib_le_two_pow_arm1_Ioc. -/
theorem sum_fib_le_two_pow_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_fib_le_two_pow_filter_Ioc

/-- sum_fib_le_sum_fib_succ_arm1_Ioc. -/
theorem sum_fib_le_sum_fib_succ_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_le_sum_fib_succ_filter_Ioc

/-- sum_fib_add_two_arm2_Ioc. -/
theorem sum_fib_add_two_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 2)) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1)) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_fib_add_two_filter_Ioc

/-- card_le_sum_fib_succ_arm2_Ioc. -/
theorem card_le_sum_fib_succ_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  card_le_sum_fib_succ_filter_Ioc

/-- sum_fib_le_card_mul_arm2_Ioc. -/
theorem sum_fib_le_card_mul_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * Nat.fib M :=
  sum_fib_le_card_mul_filter_Ioc h

/-- sum_fib_mono_arm2_Ioc. -/
theorem sum_fib_mono_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_fib_mono_filter_Ioc h

/-- sum_fib_succ_pos_arm2_Ioc. -/
theorem sum_fib_succ_pos_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_succ_pos_filter_Ioc h

/-- sum_add_fib_arm2_Ioc. -/
theorem sum_add_fib_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (Nat.fib (f L) + Nat.fib (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_add_fib_filter_Ioc

/-- sum_const_mul_fib_arm2_Ioc. -/
theorem sum_const_mul_fib_arm2_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), c * Nat.fib (f L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_const_mul_fib_filter_Ioc

/-- sum_fib_le_two_pow_arm2_Ioc. -/
theorem sum_fib_le_two_pow_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_fib_le_two_pow_filter_Ioc

/-- sum_fib_le_sum_fib_succ_arm2_Ioc. -/
theorem sum_fib_le_sum_fib_succ_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_le_sum_fib_succ_filter_Ioc

/-- sum_fib_add_two_either_Ioc. -/
theorem sum_fib_add_two_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 2)) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1)) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_fib_add_two_filter_Ioc

/-- card_le_sum_fib_succ_either_Ioc. -/
theorem card_le_sum_fib_succ_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  card_le_sum_fib_succ_filter_Ioc

/-- sum_fib_le_card_mul_either_Ioc. -/
theorem sum_fib_le_card_mul_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * Nat.fib M :=
  sum_fib_le_card_mul_filter_Ioc h

/-- sum_fib_mono_either_Ioc. -/
theorem sum_fib_mono_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_fib_mono_filter_Ioc h

/-- sum_fib_succ_pos_either_Ioc. -/
theorem sum_fib_succ_pos_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_succ_pos_filter_Ioc h

/-- sum_add_fib_either_Ioc. -/
theorem sum_add_fib_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (Nat.fib (f L) + Nat.fib (g L))) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_add_fib_filter_Ioc

/-- sum_const_mul_fib_either_Ioc. -/
theorem sum_const_mul_fib_either_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), c * Nat.fib (f L)) = c * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_const_mul_fib_filter_Ioc

/-- sum_fib_le_two_pow_either_Ioc. -/
theorem sum_fib_le_two_pow_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_fib_le_two_pow_filter_Ioc

/-- sum_fib_le_sum_fib_succ_either_Ioc. -/
theorem sum_fib_le_sum_fib_succ_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_le_sum_fib_succ_filter_Ioc

/-- sum_fib_add_two_both_Ioc. -/
theorem sum_fib_add_two_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 2)) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1)) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_fib_add_two_filter_Ioc

/-- card_le_sum_fib_succ_both_Ioc. -/
theorem card_le_sum_fib_succ_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  card_le_sum_fib_succ_filter_Ioc

/-- sum_fib_le_card_mul_both_Ioc. -/
theorem sum_fib_le_card_mul_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * Nat.fib M :=
  sum_fib_le_card_mul_filter_Ioc h

/-- sum_fib_mono_both_Ioc. -/
theorem sum_fib_mono_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_fib_mono_filter_Ioc h

/-- sum_fib_succ_pos_both_Ioc. -/
theorem sum_fib_succ_pos_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_succ_pos_filter_Ioc h

/-- sum_add_fib_both_Ioc. -/
theorem sum_add_fib_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (Nat.fib (f L) + Nat.fib (g L))) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_add_fib_filter_Ioc

/-- sum_const_mul_fib_both_Ioc. -/
theorem sum_const_mul_fib_both_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), c * Nat.fib (f L)) = c * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_const_mul_fib_filter_Ioc

/-- sum_fib_le_two_pow_both_Ioc. -/
theorem sum_fib_le_two_pow_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_fib_le_two_pow_filter_Ioc

/-- sum_fib_le_sum_fib_succ_both_Ioc. -/
theorem sum_fib_le_sum_fib_succ_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_le_sum_fib_succ_filter_Ioc

/-- sum_fib_add_two_neither_Ioc. -/
theorem sum_fib_add_two_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 2)) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1)) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_fib_add_two_filter_Ioc

/-- card_le_sum_fib_succ_neither_Ioc. -/
theorem card_le_sum_fib_succ_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  card_le_sum_fib_succ_filter_Ioc

/-- sum_fib_le_card_mul_neither_Ioc. -/
theorem sum_fib_le_card_mul_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * Nat.fib M :=
  sum_fib_le_card_mul_filter_Ioc h

/-- sum_fib_mono_neither_Ioc. -/
theorem sum_fib_mono_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_fib_mono_filter_Ioc h

/-- sum_fib_succ_pos_neither_Ioc. -/
theorem sum_fib_succ_pos_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_succ_pos_filter_Ioc h

/-- sum_add_fib_neither_Ioc. -/
theorem sum_add_fib_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (Nat.fib (f L) + Nat.fib (g L))) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_add_fib_filter_Ioc

/-- sum_const_mul_fib_neither_Ioc. -/
theorem sum_const_mul_fib_neither_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), c * Nat.fib (f L)) = c * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_const_mul_fib_filter_Ioc

/-- sum_fib_le_two_pow_neither_Ioc. -/
theorem sum_fib_le_two_pow_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_fib_le_two_pow_filter_Ioc

/-- sum_fib_le_sum_fib_succ_neither_Ioc. -/
theorem sum_fib_le_sum_fib_succ_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_le_sum_fib_succ_filter_Ioc

/-- sum_fib_add_two_exactlyOne_Ioc. -/
theorem sum_fib_add_two_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 2)) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1)) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_fib_add_two_filter_Ioc

/-- card_le_sum_fib_succ_exactlyOne_Ioc. -/
theorem card_le_sum_fib_succ_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  card_le_sum_fib_succ_filter_Ioc

/-- sum_fib_le_card_mul_exactlyOne_Ioc. -/
theorem sum_fib_le_card_mul_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * Nat.fib M :=
  sum_fib_le_card_mul_filter_Ioc h

/-- sum_fib_mono_exactlyOne_Ioc. -/
theorem sum_fib_mono_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_fib_mono_filter_Ioc h

/-- sum_fib_succ_pos_exactlyOne_Ioc. -/
theorem sum_fib_succ_pos_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_succ_pos_filter_Ioc h

/-- sum_add_fib_exactlyOne_Ioc. -/
theorem sum_add_fib_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (Nat.fib (f L) + Nat.fib (g L))) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_add_fib_filter_Ioc

/-- sum_const_mul_fib_exactlyOne_Ioc. -/
theorem sum_const_mul_fib_exactlyOne_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), c * Nat.fib (f L)) = c * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_const_mul_fib_filter_Ioc

/-- sum_fib_le_two_pow_exactlyOne_Ioc. -/
theorem sum_fib_le_two_pow_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_fib_le_two_pow_filter_Ioc

/-- sum_fib_le_sum_fib_succ_exactlyOne_Ioc. -/
theorem sum_fib_le_sum_fib_succ_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_le_sum_fib_succ_filter_Ioc

/-- sum_fib_add_two_arm1Only_Ioc. -/
theorem sum_fib_add_two_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 2)) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1)) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_fib_add_two_filter_Ioc

/-- card_le_sum_fib_succ_arm1Only_Ioc. -/
theorem card_le_sum_fib_succ_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  card_le_sum_fib_succ_filter_Ioc

/-- sum_fib_le_card_mul_arm1Only_Ioc. -/
theorem sum_fib_le_card_mul_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * Nat.fib M :=
  sum_fib_le_card_mul_filter_Ioc h

/-- sum_fib_mono_arm1Only_Ioc. -/
theorem sum_fib_mono_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_fib_mono_filter_Ioc h

/-- sum_fib_succ_pos_arm1Only_Ioc. -/
theorem sum_fib_succ_pos_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_succ_pos_filter_Ioc h

/-- sum_add_fib_arm1Only_Ioc. -/
theorem sum_add_fib_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.fib (f L) + Nat.fib (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_add_fib_filter_Ioc

/-- sum_const_mul_fib_arm1Only_Ioc. -/
theorem sum_const_mul_fib_arm1Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), c * Nat.fib (f L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_const_mul_fib_filter_Ioc

/-- sum_fib_le_two_pow_arm1Only_Ioc. -/
theorem sum_fib_le_two_pow_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_fib_le_two_pow_filter_Ioc

/-- sum_fib_le_sum_fib_succ_arm1Only_Ioc. -/
theorem sum_fib_le_sum_fib_succ_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_le_sum_fib_succ_filter_Ioc

/-- sum_fib_add_two_arm2Only_Ioc. -/
theorem sum_fib_add_two_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 2)) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1)) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_fib_add_two_filter_Ioc

/-- card_le_sum_fib_succ_arm2Only_Ioc. -/
theorem card_le_sum_fib_succ_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  card_le_sum_fib_succ_filter_Ioc

/-- sum_fib_le_card_mul_arm2Only_Ioc. -/
theorem sum_fib_le_card_mul_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * Nat.fib M :=
  sum_fib_le_card_mul_filter_Ioc h

/-- sum_fib_mono_arm2Only_Ioc. -/
theorem sum_fib_mono_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_fib_mono_filter_Ioc h

/-- sum_fib_succ_pos_arm2Only_Ioc. -/
theorem sum_fib_succ_pos_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} (h : (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_succ_pos_filter_Ioc h

/-- sum_add_fib_arm2Only_Ioc. -/
theorem sum_add_fib_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (Nat.fib (f L) + Nat.fib (g L))) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (g L) :=
  sum_add_fib_filter_Ioc

/-- sum_const_mul_fib_arm2Only_Ioc. -/
theorem sum_const_mul_fib_arm2Only_Ioc {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), c * Nat.fib (f L)) = c * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L) :=
  sum_const_mul_fib_filter_Ioc

/-- sum_fib_le_two_pow_arm2Only_Ioc. -/
theorem sum_fib_le_two_pow_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), 2 ^ (f L) :=
  sum_fib_le_two_pow_filter_Ioc

/-- sum_fib_le_sum_fib_succ_arm2Only_Ioc. -/
theorem sum_fib_le_sum_fib_succ_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.fib (f L + 1) :=
  sum_fib_le_sum_fib_succ_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_fib_add_two_filter_Ioc

#print axioms B17SlopeTests.card_le_sum_fib_succ_filter_Ioc

#print axioms B17SlopeTests.sum_fib_le_card_mul_filter_Ioc

#print axioms B17SlopeTests.sum_fib_mono_filter_Ioc

#print axioms B17SlopeTests.sum_fib_succ_pos_filter_Ioc

#print axioms B17SlopeTests.sum_add_fib_filter_Ioc

#print axioms B17SlopeTests.sum_const_mul_fib_filter_Ioc

#print axioms B17SlopeTests.sum_fib_le_two_pow_filter_Ioc

#print axioms B17SlopeTests.sum_fib_le_sum_fib_succ_filter_Ioc

#print axioms B17SlopeTests.sum_fib_add_two_arm1_Ioc

#print axioms B17SlopeTests.card_le_sum_fib_succ_arm1_Ioc

#print axioms B17SlopeTests.sum_fib_le_card_mul_arm1_Ioc

#print axioms B17SlopeTests.sum_fib_mono_arm1_Ioc

#print axioms B17SlopeTests.sum_fib_succ_pos_arm1_Ioc

#print axioms B17SlopeTests.sum_add_fib_arm1_Ioc

#print axioms B17SlopeTests.sum_const_mul_fib_arm1_Ioc

#print axioms B17SlopeTests.sum_fib_le_two_pow_arm1_Ioc

#print axioms B17SlopeTests.sum_fib_le_sum_fib_succ_arm1_Ioc

#print axioms B17SlopeTests.sum_fib_add_two_arm2_Ioc

#print axioms B17SlopeTests.card_le_sum_fib_succ_arm2_Ioc

#print axioms B17SlopeTests.sum_fib_le_card_mul_arm2_Ioc

#print axioms B17SlopeTests.sum_fib_mono_arm2_Ioc

#print axioms B17SlopeTests.sum_fib_succ_pos_arm2_Ioc

#print axioms B17SlopeTests.sum_add_fib_arm2_Ioc

#print axioms B17SlopeTests.sum_const_mul_fib_arm2_Ioc

#print axioms B17SlopeTests.sum_fib_le_two_pow_arm2_Ioc

#print axioms B17SlopeTests.sum_fib_le_sum_fib_succ_arm2_Ioc

#print axioms B17SlopeTests.sum_fib_add_two_either_Ioc

#print axioms B17SlopeTests.card_le_sum_fib_succ_either_Ioc

#print axioms B17SlopeTests.sum_fib_le_card_mul_either_Ioc

#print axioms B17SlopeTests.sum_fib_mono_either_Ioc

#print axioms B17SlopeTests.sum_fib_succ_pos_either_Ioc

#print axioms B17SlopeTests.sum_add_fib_either_Ioc

#print axioms B17SlopeTests.sum_const_mul_fib_either_Ioc

#print axioms B17SlopeTests.sum_fib_le_two_pow_either_Ioc

#print axioms B17SlopeTests.sum_fib_le_sum_fib_succ_either_Ioc

#print axioms B17SlopeTests.sum_fib_add_two_both_Ioc

#print axioms B17SlopeTests.card_le_sum_fib_succ_both_Ioc

#print axioms B17SlopeTests.sum_fib_le_card_mul_both_Ioc

#print axioms B17SlopeTests.sum_fib_mono_both_Ioc

#print axioms B17SlopeTests.sum_fib_succ_pos_both_Ioc

#print axioms B17SlopeTests.sum_add_fib_both_Ioc

#print axioms B17SlopeTests.sum_const_mul_fib_both_Ioc

#print axioms B17SlopeTests.sum_fib_le_two_pow_both_Ioc

#print axioms B17SlopeTests.sum_fib_le_sum_fib_succ_both_Ioc

#print axioms B17SlopeTests.sum_fib_add_two_neither_Ioc

#print axioms B17SlopeTests.card_le_sum_fib_succ_neither_Ioc

#print axioms B17SlopeTests.sum_fib_le_card_mul_neither_Ioc

#print axioms B17SlopeTests.sum_fib_mono_neither_Ioc

#print axioms B17SlopeTests.sum_fib_succ_pos_neither_Ioc

#print axioms B17SlopeTests.sum_add_fib_neither_Ioc

#print axioms B17SlopeTests.sum_const_mul_fib_neither_Ioc

#print axioms B17SlopeTests.sum_fib_le_two_pow_neither_Ioc

#print axioms B17SlopeTests.sum_fib_le_sum_fib_succ_neither_Ioc

#print axioms B17SlopeTests.sum_fib_add_two_exactlyOne_Ioc

#print axioms B17SlopeTests.card_le_sum_fib_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_fib_le_card_mul_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_fib_mono_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_fib_succ_pos_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_add_fib_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_const_mul_fib_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_fib_le_two_pow_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_fib_le_sum_fib_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_fib_add_two_arm1Only_Ioc

#print axioms B17SlopeTests.card_le_sum_fib_succ_arm1Only_Ioc

#print axioms B17SlopeTests.sum_fib_le_card_mul_arm1Only_Ioc

#print axioms B17SlopeTests.sum_fib_mono_arm1Only_Ioc

#print axioms B17SlopeTests.sum_fib_succ_pos_arm1Only_Ioc

#print axioms B17SlopeTests.sum_add_fib_arm1Only_Ioc

#print axioms B17SlopeTests.sum_const_mul_fib_arm1Only_Ioc

#print axioms B17SlopeTests.sum_fib_le_two_pow_arm1Only_Ioc

#print axioms B17SlopeTests.sum_fib_le_sum_fib_succ_arm1Only_Ioc

#print axioms B17SlopeTests.sum_fib_add_two_arm2Only_Ioc

#print axioms B17SlopeTests.card_le_sum_fib_succ_arm2Only_Ioc

#print axioms B17SlopeTests.sum_fib_le_card_mul_arm2Only_Ioc

#print axioms B17SlopeTests.sum_fib_mono_arm2Only_Ioc

#print axioms B17SlopeTests.sum_fib_succ_pos_arm2Only_Ioc

#print axioms B17SlopeTests.sum_add_fib_arm2Only_Ioc

#print axioms B17SlopeTests.sum_const_mul_fib_arm2Only_Ioc

#print axioms B17SlopeTests.sum_fib_le_two_pow_arm2Only_Ioc

#print axioms B17SlopeTests.sum_fib_le_sum_fib_succ_arm2Only_Ioc
