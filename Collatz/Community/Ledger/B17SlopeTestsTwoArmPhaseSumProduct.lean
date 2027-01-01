import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumClamp

/-!
# B17 slope tests: product weights over arm phases

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices recovered the distribution,
truncation and clamp of one arbitrary nonnegative weight over
each arm phase in a horizon window.  Here are two arbitrary
nonnegative weights `f g : ℕ → ℕ` and their product: the
Cauchy--Schwarz bound for the product sum, the cardinality
bound `(∑ f)^2 ≤ card * ∑ f^2`, the AM--GM bound
`2 * ∑ f * g ≤ ∑ f^2 + ∑ g^2`, domination of the product sum
by a pointwise bound on one factor, monotonicity in each
factor, additivity in the first factor, and constant scaling.
This is not another fixed moment: both weights are arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: Cauchy--Schwarz for the product of two weights. -/
theorem sum_mul_weight_sq_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g L) ^ 2 ≤
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L ^ 2) *
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Generic: the squared sum is at most the cardinality times
the sum of squares. -/
theorem sum_sq_le_card_mul_sum_sq_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) ^ 2 ≤
      (Finset.filter p (Finset.Ioc J K)).card *
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L ^ 2 := by
  have h := sum_mul_weight_sq_le_filter_Ioc
    (p := p) (J := J) (K := K) (f := f) (g := fun _ => 1)
  simpa [mul_comm] using h

/-- Generic: AM--GM bound for the product sum. -/
theorem two_mul_sum_mul_weight_le_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    2 * (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g L) ≤
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L ^ 2) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L ^ 2 := by
  have key : ∀ a b : ℕ, 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    intro a b
    rcases le_total a b with h | h
    · obtain ⟨c, rfl⟩ := Nat.le.dest h
      have e1 : (a + c) ^ 2 = a ^ 2 + 2 * (a * c) + c ^ 2 := by ring
      have e2 : 2 * (a * (a + c)) = 2 * a ^ 2 + 2 * (a * c) := by ring
      omega
    · obtain ⟨c, rfl⟩ := Nat.le.dest h
      have e1 : (b + c) ^ 2 = b ^ 2 + 2 * (b * c) + c ^ 2 := by ring
      have e2 : 2 * ((b + c) * b) = 2 * b ^ 2 + 2 * (b * c) := by ring
      omega
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun L _ => key (f L) (g L))

/-- Generic: a pointwise bound on one factor dominates the
product sum. -/
theorem sum_mul_weight_le_of_le_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), g L ≤ c) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g L) ≤
      c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun L hL => by
    have hL' := h L hL
    calc f L * g L ≤ f L * c :=
          Nat.mul_le_mul_left _ hL'
      _ = c * f L := by ring)

/-- Generic: the product sum is monotone in the first factor. -/
theorem sum_mul_weight_mono_left_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f f' g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ f' L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g L) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f' L * g L :=
  Finset.sum_le_sum (fun L hL =>
    Nat.mul_le_mul_right _ (h L hL))

/-- Generic: the product sum is monotone in the second factor. -/
theorem sum_mul_weight_mono_right_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f g g' : ℕ → ℕ}
    (h : ∀ L ∈ Finset.filter p (Finset.Ioc J K), g L ≤ g' L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g L) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g' L :=
  Finset.sum_le_sum (fun L hL =>
    Nat.mul_le_mul_left _ (h L hL))

/-- Generic: the product sum is additive in the first factor. -/
theorem sum_add_mul_weight_filter_Ioc
    {p : ℕ → Prop} {J K : ℕ} {f₁ f₂ g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (f₁ L + f₂ L) * g L) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f₁ L * g L) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f₂ L * g L := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun L _ => by ring)

/-- Generic: constant scaling of the first factor. -/
theorem sum_const_mul_mul_weight_filter_Ioc
    {p : ℕ → Prop} {J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
        (c * f L) * g L) =
      c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L * g L := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun L _ => by ring)


/-- sum_mul_weight_sq_le_arm1_Ioc. -/
theorem sum_mul_weight_sq_le_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * g L) ^ 2 ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ^ 2) * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_mul_weight_sq_le_filter_Ioc

/-- sum_sq_le_card_mul_sum_sq_arm1_Ioc. -/
theorem sum_sq_le_card_mul_sum_sq_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) ^ 2 ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ^ 2 :=
  sum_sq_le_card_mul_sum_sq_filter_Ioc

/-- two_mul_sum_mul_weight_le_arm1_Ioc. -/
theorem two_mul_sum_mul_weight_le_arm1_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    2 * (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  two_mul_sum_mul_weight_le_filter_Ioc

/-- sum_mul_weight_le_of_le_arm1_Ioc. -/
theorem sum_mul_weight_le_of_le_arm1_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ c * ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_weight_le_of_le_filter_Ioc h

/-- sum_mul_weight_mono_left_arm1_Ioc. -/
theorem sum_mul_weight_mono_left_arm1_Ioc {r J K : ℕ} {f f' g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ f' L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f' L * g L :=
  sum_mul_weight_mono_left_filter_Ioc h

/-- sum_mul_weight_mono_right_arm1_Ioc. -/
theorem sum_mul_weight_mono_right_arm1_Ioc {r J K : ℕ} {f g g' : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L ≤ g' L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * g' L :=
  sum_mul_weight_mono_right_filter_Ioc h

/-- sum_add_mul_weight_arm1_Ioc. -/
theorem sum_add_mul_weight_arm1_Ioc {r J K : ℕ} {f₁ f₂ g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f₁ L + f₂ L) * g L) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f₁ L * g L) + ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f₂ L * g L :=
  sum_add_mul_weight_filter_Ioc

/-- sum_const_mul_mul_weight_arm1_Ioc. -/
theorem sum_const_mul_mul_weight_arm1_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (c * f L) * g L) = c * (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L * g L) :=
  sum_const_mul_mul_weight_filter_Ioc

/-- sum_mul_weight_sq_le_arm2_Ioc. -/
theorem sum_mul_weight_sq_le_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * g L) ^ 2 ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ^ 2) * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_mul_weight_sq_le_filter_Ioc

/-- sum_sq_le_card_mul_sum_sq_arm2_Ioc. -/
theorem sum_sq_le_card_mul_sum_sq_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) ^ 2 ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ^ 2 :=
  sum_sq_le_card_mul_sum_sq_filter_Ioc

/-- two_mul_sum_mul_weight_le_arm2_Ioc. -/
theorem two_mul_sum_mul_weight_le_arm2_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    2 * (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  two_mul_sum_mul_weight_le_filter_Ioc

/-- sum_mul_weight_le_of_le_arm2_Ioc. -/
theorem sum_mul_weight_le_of_le_arm2_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ c * ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_weight_le_of_le_filter_Ioc h

/-- sum_mul_weight_mono_left_arm2_Ioc. -/
theorem sum_mul_weight_mono_left_arm2_Ioc {r J K : ℕ} {f f' g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ f' L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f' L * g L :=
  sum_mul_weight_mono_left_filter_Ioc h

/-- sum_mul_weight_mono_right_arm2_Ioc. -/
theorem sum_mul_weight_mono_right_arm2_Ioc {r J K : ℕ} {f g g' : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L ≤ g' L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * g' L :=
  sum_mul_weight_mono_right_filter_Ioc h

/-- sum_add_mul_weight_arm2_Ioc. -/
theorem sum_add_mul_weight_arm2_Ioc {r J K : ℕ} {f₁ f₂ g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f₁ L + f₂ L) * g L) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f₁ L * g L) + ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f₂ L * g L :=
  sum_add_mul_weight_filter_Ioc

/-- sum_const_mul_mul_weight_arm2_Ioc. -/
theorem sum_const_mul_mul_weight_arm2_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (c * f L) * g L) = c * (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L * g L) :=
  sum_const_mul_mul_weight_filter_Ioc

/-- sum_mul_weight_sq_le_either_Ioc. -/
theorem sum_mul_weight_sq_le_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * g L) ^ 2 ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2) * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_mul_weight_sq_le_filter_Ioc

/-- sum_sq_le_card_mul_sum_sq_either_Ioc. -/
theorem sum_sq_le_card_mul_sum_sq_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) ^ 2 ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2 :=
  sum_sq_le_card_mul_sum_sq_filter_Ioc

/-- two_mul_sum_mul_weight_le_either_Ioc. -/
theorem two_mul_sum_mul_weight_le_either_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    2 * (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  two_mul_sum_mul_weight_le_filter_Ioc

/-- sum_mul_weight_le_of_le_either_Ioc. -/
theorem sum_mul_weight_le_of_le_either_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ c * ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_weight_le_of_le_filter_Ioc h

/-- sum_mul_weight_mono_left_either_Ioc. -/
theorem sum_mul_weight_mono_left_either_Ioc {r J K : ℕ} {f f' g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ f' L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f' L * g L :=
  sum_mul_weight_mono_left_filter_Ioc h

/-- sum_mul_weight_mono_right_either_Ioc. -/
theorem sum_mul_weight_mono_right_either_Ioc {r J K : ℕ} {f g g' : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L ≤ g' L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * g' L :=
  sum_mul_weight_mono_right_filter_Ioc h

/-- sum_add_mul_weight_either_Ioc. -/
theorem sum_add_mul_weight_either_Ioc {r J K : ℕ} {f₁ f₂ g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f₁ L + f₂ L) * g L) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f₁ L * g L) + ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f₂ L * g L :=
  sum_add_mul_weight_filter_Ioc

/-- sum_const_mul_mul_weight_either_Ioc. -/
theorem sum_const_mul_mul_weight_either_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (c * f L) * g L) = c * (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L * g L) :=
  sum_const_mul_mul_weight_filter_Ioc

/-- sum_mul_weight_sq_le_both_Ioc. -/
theorem sum_mul_weight_sq_le_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * g L) ^ 2 ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ^ 2) * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_mul_weight_sq_le_filter_Ioc

/-- sum_sq_le_card_mul_sum_sq_both_Ioc. -/
theorem sum_sq_le_card_mul_sum_sq_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) ^ 2 ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ^ 2 :=
  sum_sq_le_card_mul_sum_sq_filter_Ioc

/-- two_mul_sum_mul_weight_le_both_Ioc. -/
theorem two_mul_sum_mul_weight_le_both_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    2 * (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  two_mul_sum_mul_weight_le_filter_Ioc

/-- sum_mul_weight_le_of_le_both_Ioc. -/
theorem sum_mul_weight_le_of_le_both_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ c * ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_weight_le_of_le_filter_Ioc h

/-- sum_mul_weight_mono_left_both_Ioc. -/
theorem sum_mul_weight_mono_left_both_Ioc {r J K : ℕ} {f f' g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ f' L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f' L * g L :=
  sum_mul_weight_mono_left_filter_Ioc h

/-- sum_mul_weight_mono_right_both_Ioc. -/
theorem sum_mul_weight_mono_right_both_Ioc {r J K : ℕ} {f g g' : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L ≤ g' L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * g' L :=
  sum_mul_weight_mono_right_filter_Ioc h

/-- sum_add_mul_weight_both_Ioc. -/
theorem sum_add_mul_weight_both_Ioc {r J K : ℕ} {f₁ f₂ g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f₁ L + f₂ L) * g L) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f₁ L * g L) + ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f₂ L * g L :=
  sum_add_mul_weight_filter_Ioc

/-- sum_const_mul_mul_weight_both_Ioc. -/
theorem sum_const_mul_mul_weight_both_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (c * f L) * g L) = c * (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L * g L) :=
  sum_const_mul_mul_weight_filter_Ioc

/-- sum_mul_weight_sq_le_neither_Ioc. -/
theorem sum_mul_weight_sq_le_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * g L) ^ 2 ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2) * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_mul_weight_sq_le_filter_Ioc

/-- sum_sq_le_card_mul_sum_sq_neither_Ioc. -/
theorem sum_sq_le_card_mul_sum_sq_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) ^ 2 ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2 :=
  sum_sq_le_card_mul_sum_sq_filter_Ioc

/-- two_mul_sum_mul_weight_le_neither_Ioc. -/
theorem two_mul_sum_mul_weight_le_neither_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    2 * (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  two_mul_sum_mul_weight_le_filter_Ioc

/-- sum_mul_weight_le_of_le_neither_Ioc. -/
theorem sum_mul_weight_le_of_le_neither_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ c * ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_weight_le_of_le_filter_Ioc h

/-- sum_mul_weight_mono_left_neither_Ioc. -/
theorem sum_mul_weight_mono_left_neither_Ioc {r J K : ℕ} {f f' g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ f' L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f' L * g L :=
  sum_mul_weight_mono_left_filter_Ioc h

/-- sum_mul_weight_mono_right_neither_Ioc. -/
theorem sum_mul_weight_mono_right_neither_Ioc {r J K : ℕ} {f g g' : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L ≤ g' L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * g' L :=
  sum_mul_weight_mono_right_filter_Ioc h

/-- sum_add_mul_weight_neither_Ioc. -/
theorem sum_add_mul_weight_neither_Ioc {r J K : ℕ} {f₁ f₂ g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f₁ L + f₂ L) * g L) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f₁ L * g L) + ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f₂ L * g L :=
  sum_add_mul_weight_filter_Ioc

/-- sum_const_mul_mul_weight_neither_Ioc. -/
theorem sum_const_mul_mul_weight_neither_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (c * f L) * g L) = c * (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L * g L) :=
  sum_const_mul_mul_weight_filter_Ioc

/-- sum_mul_weight_sq_le_exactlyOne_Ioc. -/
theorem sum_mul_weight_sq_le_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * g L) ^ 2 ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ^ 2) * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_mul_weight_sq_le_filter_Ioc

/-- sum_sq_le_card_mul_sum_sq_exactlyOne_Ioc. -/
theorem sum_sq_le_card_mul_sum_sq_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) ^ 2 ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ^ 2 :=
  sum_sq_le_card_mul_sum_sq_filter_Ioc

/-- two_mul_sum_mul_weight_le_exactlyOne_Ioc. -/
theorem two_mul_sum_mul_weight_le_exactlyOne_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    2 * (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  two_mul_sum_mul_weight_le_filter_Ioc

/-- sum_mul_weight_le_of_le_exactlyOne_Ioc. -/
theorem sum_mul_weight_le_of_le_exactlyOne_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ c * ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_weight_le_of_le_filter_Ioc h

/-- sum_mul_weight_mono_left_exactlyOne_Ioc. -/
theorem sum_mul_weight_mono_left_exactlyOne_Ioc {r J K : ℕ} {f f' g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ f' L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f' L * g L :=
  sum_mul_weight_mono_left_filter_Ioc h

/-- sum_mul_weight_mono_right_exactlyOne_Ioc. -/
theorem sum_mul_weight_mono_right_exactlyOne_Ioc {r J K : ℕ} {f g g' : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L ≤ g' L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * g' L :=
  sum_mul_weight_mono_right_filter_Ioc h

/-- sum_add_mul_weight_exactlyOne_Ioc. -/
theorem sum_add_mul_weight_exactlyOne_Ioc {r J K : ℕ} {f₁ f₂ g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f₁ L + f₂ L) * g L) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f₁ L * g L) + ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f₂ L * g L :=
  sum_add_mul_weight_filter_Ioc

/-- sum_const_mul_mul_weight_exactlyOne_Ioc. -/
theorem sum_const_mul_mul_weight_exactlyOne_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (c * f L) * g L) = c * (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L * g L) :=
  sum_const_mul_mul_weight_filter_Ioc

/-- sum_mul_weight_sq_le_arm1Only_Ioc. -/
theorem sum_mul_weight_sq_le_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) ^ 2 ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2) * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_mul_weight_sq_le_filter_Ioc

/-- sum_sq_le_card_mul_sum_sq_arm1Only_Ioc. -/
theorem sum_sq_le_card_mul_sum_sq_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) ^ 2 ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2 :=
  sum_sq_le_card_mul_sum_sq_filter_Ioc

/-- two_mul_sum_mul_weight_le_arm1Only_Ioc. -/
theorem two_mul_sum_mul_weight_le_arm1Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    2 * (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  two_mul_sum_mul_weight_le_filter_Ioc

/-- sum_mul_weight_le_of_le_arm1Only_Ioc. -/
theorem sum_mul_weight_le_of_le_arm1Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ c * ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_weight_le_of_le_filter_Ioc h

/-- sum_mul_weight_mono_left_arm1Only_Ioc. -/
theorem sum_mul_weight_mono_left_arm1Only_Ioc {r J K : ℕ} {f f' g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ f' L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f' L * g L :=
  sum_mul_weight_mono_left_filter_Ioc h

/-- sum_mul_weight_mono_right_arm1Only_Ioc. -/
theorem sum_mul_weight_mono_right_arm1Only_Ioc {r J K : ℕ} {f g g' : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L ≤ g' L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * g' L :=
  sum_mul_weight_mono_right_filter_Ioc h

/-- sum_add_mul_weight_arm1Only_Ioc. -/
theorem sum_add_mul_weight_arm1Only_Ioc {r J K : ℕ} {f₁ f₂ g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f₁ L + f₂ L) * g L) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f₁ L * g L) + ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f₂ L * g L :=
  sum_add_mul_weight_filter_Ioc

/-- sum_const_mul_mul_weight_arm1Only_Ioc. -/
theorem sum_const_mul_mul_weight_arm1Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (c * f L) * g L) = c * (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) :=
  sum_const_mul_mul_weight_filter_Ioc

/-- sum_mul_weight_sq_le_arm2Only_Ioc. -/
theorem sum_mul_weight_sq_le_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) ^ 2 ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2) * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  sum_mul_weight_sq_le_filter_Ioc

/-- sum_sq_le_card_mul_sum_sq_arm2Only_Ioc. -/
theorem sum_sq_le_card_mul_sum_sq_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) ^ 2 ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2 :=
  sum_sq_le_card_mul_sum_sq_filter_Ioc

/-- two_mul_sum_mul_weight_le_arm2Only_Ioc. -/
theorem two_mul_sum_mul_weight_le_arm2Only_Ioc {r J K : ℕ} {f g : ℕ → ℕ} :
    2 * (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ^ 2) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ^ 2 :=
  two_mul_sum_mul_weight_le_filter_Ioc

/-- sum_mul_weight_le_of_le_arm2Only_Ioc. -/
theorem sum_mul_weight_le_of_le_arm2Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ≤ c) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ c * ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  sum_mul_weight_le_of_le_filter_Ioc h

/-- sum_mul_weight_mono_left_arm2Only_Ioc. -/
theorem sum_mul_weight_mono_left_arm2Only_Ioc {r J K : ℕ} {f f' g : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ f' L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f' L * g L :=
  sum_mul_weight_mono_left_filter_Ioc h

/-- sum_mul_weight_mono_right_arm2Only_Ioc. -/
theorem sum_mul_weight_mono_right_arm2Only_Ioc {r J K : ℕ} {f g g' : ℕ → ℕ} (h : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L ≤ g' L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * g' L :=
  sum_mul_weight_mono_right_filter_Ioc h

/-- sum_add_mul_weight_arm2Only_Ioc. -/
theorem sum_add_mul_weight_arm2Only_Ioc {r J K : ℕ} {f₁ f₂ g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f₁ L + f₂ L) * g L) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f₁ L * g L) + ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f₂ L * g L :=
  sum_add_mul_weight_filter_Ioc

/-- sum_const_mul_mul_weight_arm2Only_Ioc. -/
theorem sum_const_mul_mul_weight_arm2Only_Ioc {r J K c : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (c * f L) * g L) = c * (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L * g L) :=
  sum_const_mul_mul_weight_filter_Ioc

#print axioms sum_mul_weight_sq_le_filter_Ioc
#print axioms sum_sq_le_card_mul_sum_sq_filter_Ioc
#print axioms two_mul_sum_mul_weight_le_filter_Ioc
#print axioms sum_mul_weight_le_of_le_filter_Ioc
#print axioms sum_mul_weight_mono_left_filter_Ioc
#print axioms sum_mul_weight_mono_right_filter_Ioc
#print axioms sum_add_mul_weight_filter_Ioc
#print axioms sum_const_mul_mul_weight_filter_Ioc
#print axioms sum_mul_weight_sq_le_both_Ioc

end B17SlopeTests
