import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumExponential

/-!
# B17 slope tests: binomial phase sums

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation, clamp, product, variance and exponential algebra of
arbitrary nonnegative weights over each arm phase in a horizon
window.  Here are the binomial-coefficient identities for
arbitrary weight `f : ℕ → ℕ` and level `k`: Pascal splitting of
the successor sum, the level-zero and level-one sums recovering
phase cardinality and the plain weight sum, the diagonal sum,
vanishing above the weight, positivity at or below the weight on
a nonempty phase, and domination of both Pascal summands by the
successor sum.  This is not another fixed moment: weight and
level are arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: Pascal splitting of the successor binomial sum. -/
theorem sum_choose_succ_succ_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L + 1) (k + 1)) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k) +
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) (k + 1) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun L _ => Nat.choose_succ_succ (f L) k)

/-- Generic: level-zero binomial sum is the phase cardinality. -/
theorem sum_choose_zero_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) 0) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  simp [Nat.choose_zero_right]

/-- Generic: level-one binomial sum is the plain weight sum. -/
theorem sum_choose_one_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) 1) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  simp [Nat.choose_one_right]

/-- Generic: diagonal binomial sum is the phase cardinality. -/
theorem sum_choose_self_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) (f L)) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  simp [Nat.choose_self]

/-- Generic: binomial sum vanishes above the weight. -/
theorem sum_choose_eq_zero_of_lt_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L < k) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k) = 0 :=
  Finset.sum_eq_zero (fun L hL =>
    Nat.choose_eq_zero_of_lt (h L hL))

/-- Generic: binomial sum is positive at or below the weight. -/
theorem sum_choose_pos_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f : ℕ → ℕ}
    (hS : (Finset.filter p (Finset.Ioc J K)).Nonempty)
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), k ≤ f L) :
    0 < ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k :=
  Finset.sum_pos (fun L hL => Nat.choose_pos (h L hL)) hS

/-- Generic: left Pascal summand is dominated by successor sum. -/
theorem sum_choose_le_succ_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) k) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L + 1) (k + 1) := by
  rw [sum_choose_succ_succ_filter_Ioc]
  exact Nat.le_add_right _ _

/-- Generic: right Pascal summand is dominated by successor sum. -/
theorem sum_choose_succ_right_le_succ_filter_Ioc
    {p : ℕ → Prop} {J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L) (k + 1)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        Nat.choose (f L + 1) (k + 1) := by
  rw [sum_choose_succ_succ_filter_Ioc]
  exact Nat.le_add_left _ _


/-- sum_choose_succ_succ_arm1_Ioc. -/
theorem sum_choose_succ_succ_arm1_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1)) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1) :=
  sum_choose_succ_succ_filter_Ioc

/-- sum_choose_zero_arm1_Ioc. -/
theorem sum_choose_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 0) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_zero_filter_Ioc

/-- sum_choose_one_arm1_Ioc. -/
theorem sum_choose_one_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 1) = ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_choose_one_filter_Ioc

/-- sum_choose_self_arm1_Ioc. -/
theorem sum_choose_self_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L)) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_self_filter_Ioc

/-- sum_choose_eq_zero_of_lt_arm1_Ioc. -/
theorem sum_choose_eq_zero_of_lt_arm1_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L < k) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = 0 :=
  sum_choose_eq_zero_of_lt_filter_Ioc h

/-- sum_choose_pos_arm1_Ioc. -/
theorem sum_choose_pos_arm1_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hS : (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  sum_choose_pos_filter_Ioc hS h

/-- sum_choose_le_succ_arm1_Ioc. -/
theorem sum_choose_le_succ_arm1_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_le_succ_filter_Ioc

/-- sum_choose_succ_right_le_succ_arm1_Ioc. -/
theorem sum_choose_succ_right_le_succ_arm1_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_succ_right_le_succ_filter_Ioc

/-- sum_choose_succ_succ_arm2_Ioc. -/
theorem sum_choose_succ_succ_arm2_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1)) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1) :=
  sum_choose_succ_succ_filter_Ioc

/-- sum_choose_zero_arm2_Ioc. -/
theorem sum_choose_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 0) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_zero_filter_Ioc

/-- sum_choose_one_arm2_Ioc. -/
theorem sum_choose_one_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 1) = ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_choose_one_filter_Ioc

/-- sum_choose_self_arm2_Ioc. -/
theorem sum_choose_self_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L)) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_self_filter_Ioc

/-- sum_choose_eq_zero_of_lt_arm2_Ioc. -/
theorem sum_choose_eq_zero_of_lt_arm2_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L < k) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = 0 :=
  sum_choose_eq_zero_of_lt_filter_Ioc h

/-- sum_choose_pos_arm2_Ioc. -/
theorem sum_choose_pos_arm2_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hS : (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  sum_choose_pos_filter_Ioc hS h

/-- sum_choose_le_succ_arm2_Ioc. -/
theorem sum_choose_le_succ_arm2_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_le_succ_filter_Ioc

/-- sum_choose_succ_right_le_succ_arm2_Ioc. -/
theorem sum_choose_succ_right_le_succ_arm2_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_succ_right_le_succ_filter_Ioc

/-- sum_choose_succ_succ_either_Ioc. -/
theorem sum_choose_succ_succ_either_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1)) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1) :=
  sum_choose_succ_succ_filter_Ioc

/-- sum_choose_zero_either_Ioc. -/
theorem sum_choose_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 0) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_zero_filter_Ioc

/-- sum_choose_one_either_Ioc. -/
theorem sum_choose_one_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 1) = ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_choose_one_filter_Ioc

/-- sum_choose_self_either_Ioc. -/
theorem sum_choose_self_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L)) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_self_filter_Ioc

/-- sum_choose_eq_zero_of_lt_either_Ioc. -/
theorem sum_choose_eq_zero_of_lt_either_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L < k) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = 0 :=
  sum_choose_eq_zero_of_lt_filter_Ioc h

/-- sum_choose_pos_either_Ioc. -/
theorem sum_choose_pos_either_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hS : (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  sum_choose_pos_filter_Ioc hS h

/-- sum_choose_le_succ_either_Ioc. -/
theorem sum_choose_le_succ_either_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_le_succ_filter_Ioc

/-- sum_choose_succ_right_le_succ_either_Ioc. -/
theorem sum_choose_succ_right_le_succ_either_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_succ_right_le_succ_filter_Ioc

/-- sum_choose_succ_succ_both_Ioc. -/
theorem sum_choose_succ_succ_both_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1)) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1) :=
  sum_choose_succ_succ_filter_Ioc

/-- sum_choose_zero_both_Ioc. -/
theorem sum_choose_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 0) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_zero_filter_Ioc

/-- sum_choose_one_both_Ioc. -/
theorem sum_choose_one_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 1) = ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_choose_one_filter_Ioc

/-- sum_choose_self_both_Ioc. -/
theorem sum_choose_self_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L)) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_self_filter_Ioc

/-- sum_choose_eq_zero_of_lt_both_Ioc. -/
theorem sum_choose_eq_zero_of_lt_both_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L < k) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = 0 :=
  sum_choose_eq_zero_of_lt_filter_Ioc h

/-- sum_choose_pos_both_Ioc. -/
theorem sum_choose_pos_both_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hS : (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  sum_choose_pos_filter_Ioc hS h

/-- sum_choose_le_succ_both_Ioc. -/
theorem sum_choose_le_succ_both_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_le_succ_filter_Ioc

/-- sum_choose_succ_right_le_succ_both_Ioc. -/
theorem sum_choose_succ_right_le_succ_both_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_succ_right_le_succ_filter_Ioc

/-- sum_choose_succ_succ_neither_Ioc. -/
theorem sum_choose_succ_succ_neither_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1)) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1) :=
  sum_choose_succ_succ_filter_Ioc

/-- sum_choose_zero_neither_Ioc. -/
theorem sum_choose_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 0) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_zero_filter_Ioc

/-- sum_choose_one_neither_Ioc. -/
theorem sum_choose_one_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 1) = ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_choose_one_filter_Ioc

/-- sum_choose_self_neither_Ioc. -/
theorem sum_choose_self_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L)) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_self_filter_Ioc

/-- sum_choose_eq_zero_of_lt_neither_Ioc. -/
theorem sum_choose_eq_zero_of_lt_neither_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L < k) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = 0 :=
  sum_choose_eq_zero_of_lt_filter_Ioc h

/-- sum_choose_pos_neither_Ioc. -/
theorem sum_choose_pos_neither_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hS : (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  sum_choose_pos_filter_Ioc hS h

/-- sum_choose_le_succ_neither_Ioc. -/
theorem sum_choose_le_succ_neither_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_le_succ_filter_Ioc

/-- sum_choose_succ_right_le_succ_neither_Ioc. -/
theorem sum_choose_succ_right_le_succ_neither_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_succ_right_le_succ_filter_Ioc

/-- sum_choose_succ_succ_exactlyOne_Ioc. -/
theorem sum_choose_succ_succ_exactlyOne_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1)) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1) :=
  sum_choose_succ_succ_filter_Ioc

/-- sum_choose_zero_exactlyOne_Ioc. -/
theorem sum_choose_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 0) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_zero_filter_Ioc

/-- sum_choose_one_exactlyOne_Ioc. -/
theorem sum_choose_one_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 1) = ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_choose_one_filter_Ioc

/-- sum_choose_self_exactlyOne_Ioc. -/
theorem sum_choose_self_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L)) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_self_filter_Ioc

/-- sum_choose_eq_zero_of_lt_exactlyOne_Ioc. -/
theorem sum_choose_eq_zero_of_lt_exactlyOne_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L < k) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = 0 :=
  sum_choose_eq_zero_of_lt_filter_Ioc h

/-- sum_choose_pos_exactlyOne_Ioc. -/
theorem sum_choose_pos_exactlyOne_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hS : (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  sum_choose_pos_filter_Ioc hS h

/-- sum_choose_le_succ_exactlyOne_Ioc. -/
theorem sum_choose_le_succ_exactlyOne_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_le_succ_filter_Ioc

/-- sum_choose_succ_right_le_succ_exactlyOne_Ioc. -/
theorem sum_choose_succ_right_le_succ_exactlyOne_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_succ_right_le_succ_filter_Ioc

/-- sum_choose_succ_succ_arm1Only_Ioc. -/
theorem sum_choose_succ_succ_arm1Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1)) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1) :=
  sum_choose_succ_succ_filter_Ioc

/-- sum_choose_zero_arm1Only_Ioc. -/
theorem sum_choose_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 0) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_zero_filter_Ioc

/-- sum_choose_one_arm1Only_Ioc. -/
theorem sum_choose_one_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 1) = ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_choose_one_filter_Ioc

/-- sum_choose_self_arm1Only_Ioc. -/
theorem sum_choose_self_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L)) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_self_filter_Ioc

/-- sum_choose_eq_zero_of_lt_arm1Only_Ioc. -/
theorem sum_choose_eq_zero_of_lt_arm1Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L < k) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = 0 :=
  sum_choose_eq_zero_of_lt_filter_Ioc h

/-- sum_choose_pos_arm1Only_Ioc. -/
theorem sum_choose_pos_arm1Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hS : (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  sum_choose_pos_filter_Ioc hS h

/-- sum_choose_le_succ_arm1Only_Ioc. -/
theorem sum_choose_le_succ_arm1Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_le_succ_filter_Ioc

/-- sum_choose_succ_right_le_succ_arm1Only_Ioc. -/
theorem sum_choose_succ_right_le_succ_arm1Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_succ_right_le_succ_filter_Ioc

/-- sum_choose_succ_succ_arm2Only_Ioc. -/
theorem sum_choose_succ_succ_arm2Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1)) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1) :=
  sum_choose_succ_succ_filter_Ioc

/-- sum_choose_zero_arm2Only_Ioc. -/
theorem sum_choose_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 0) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_zero_filter_Ioc

/-- sum_choose_one_arm2Only_Ioc. -/
theorem sum_choose_one_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) 1) = ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_choose_one_filter_Ioc

/-- sum_choose_self_arm2Only_Ioc. -/
theorem sum_choose_self_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (f L)) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_choose_self_filter_Ioc

/-- sum_choose_eq_zero_of_lt_arm2Only_Ioc. -/
theorem sum_choose_eq_zero_of_lt_arm2Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L < k) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) = 0 :=
  sum_choose_eq_zero_of_lt_filter_Ioc h

/-- sum_choose_pos_arm2Only_Ioc. -/
theorem sum_choose_pos_arm2Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} (hS : (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).Nonempty) (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), k ≤ f L) :
    0 < ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k :=
  sum_choose_pos_filter_Ioc hS h

/-- sum_choose_le_succ_arm2Only_Ioc. -/
theorem sum_choose_le_succ_arm2Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) k) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_le_succ_filter_Ioc

/-- sum_choose_succ_right_le_succ_arm2Only_Ioc. -/
theorem sum_choose_succ_right_le_succ_arm2Only_Ioc {r J K k : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L) (k + 1)) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), Nat.choose (f L + 1) (k + 1) :=
  sum_choose_succ_right_le_succ_filter_Ioc


end B17SlopeTests

#print axioms B17SlopeTests.sum_choose_succ_succ_filter_Ioc

#print axioms B17SlopeTests.sum_choose_zero_filter_Ioc

#print axioms B17SlopeTests.sum_choose_one_filter_Ioc

#print axioms B17SlopeTests.sum_choose_self_filter_Ioc

#print axioms B17SlopeTests.sum_choose_eq_zero_of_lt_filter_Ioc

#print axioms B17SlopeTests.sum_choose_pos_filter_Ioc

#print axioms B17SlopeTests.sum_choose_le_succ_filter_Ioc

#print axioms B17SlopeTests.sum_choose_succ_right_le_succ_filter_Ioc

#print axioms B17SlopeTests.sum_choose_succ_succ_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_zero_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_one_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_self_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_eq_zero_of_lt_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_pos_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_le_succ_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_succ_right_le_succ_arm1_Ioc

#print axioms B17SlopeTests.sum_choose_succ_succ_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_zero_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_one_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_self_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_eq_zero_of_lt_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_pos_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_le_succ_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_succ_right_le_succ_arm2_Ioc

#print axioms B17SlopeTests.sum_choose_succ_succ_either_Ioc

#print axioms B17SlopeTests.sum_choose_zero_either_Ioc

#print axioms B17SlopeTests.sum_choose_one_either_Ioc

#print axioms B17SlopeTests.sum_choose_self_either_Ioc

#print axioms B17SlopeTests.sum_choose_eq_zero_of_lt_either_Ioc

#print axioms B17SlopeTests.sum_choose_pos_either_Ioc

#print axioms B17SlopeTests.sum_choose_le_succ_either_Ioc

#print axioms B17SlopeTests.sum_choose_succ_right_le_succ_either_Ioc

#print axioms B17SlopeTests.sum_choose_succ_succ_both_Ioc

#print axioms B17SlopeTests.sum_choose_zero_both_Ioc

#print axioms B17SlopeTests.sum_choose_one_both_Ioc

#print axioms B17SlopeTests.sum_choose_self_both_Ioc

#print axioms B17SlopeTests.sum_choose_eq_zero_of_lt_both_Ioc

#print axioms B17SlopeTests.sum_choose_pos_both_Ioc

#print axioms B17SlopeTests.sum_choose_le_succ_both_Ioc

#print axioms B17SlopeTests.sum_choose_succ_right_le_succ_both_Ioc

#print axioms B17SlopeTests.sum_choose_succ_succ_neither_Ioc

#print axioms B17SlopeTests.sum_choose_zero_neither_Ioc

#print axioms B17SlopeTests.sum_choose_one_neither_Ioc

#print axioms B17SlopeTests.sum_choose_self_neither_Ioc

#print axioms B17SlopeTests.sum_choose_eq_zero_of_lt_neither_Ioc

#print axioms B17SlopeTests.sum_choose_pos_neither_Ioc

#print axioms B17SlopeTests.sum_choose_le_succ_neither_Ioc

#print axioms B17SlopeTests.sum_choose_succ_right_le_succ_neither_Ioc

#print axioms B17SlopeTests.sum_choose_succ_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_zero_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_one_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_self_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_eq_zero_of_lt_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_pos_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_le_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_succ_right_le_succ_exactlyOne_Ioc

#print axioms B17SlopeTests.sum_choose_succ_succ_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_zero_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_one_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_self_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_eq_zero_of_lt_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_pos_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_le_succ_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_succ_right_le_succ_arm1Only_Ioc

#print axioms B17SlopeTests.sum_choose_succ_succ_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_zero_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_one_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_self_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_eq_zero_of_lt_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_pos_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_le_succ_arm2Only_Ioc

#print axioms B17SlopeTests.sum_choose_succ_right_le_succ_arm2Only_Ioc
