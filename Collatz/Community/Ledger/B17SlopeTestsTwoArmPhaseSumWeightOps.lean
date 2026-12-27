import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumBounds

/-!
# B17 slope tests: weighted phase sums are monotone and additive in the weight

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices summed an arbitrary
nonnegative weight over each arm phase in a horizon window,
split those sums, and sandwiched them by phase cardinalities.
Here the phase sums are shown monotone in the weight
(pointwise `f ≤ g` on the phase gives sum `f` ≤ sum `g`, with
strict inequality when one phase clock is strict), additive
in the weight, and homogeneous under constant scaling, for
each of the eight phases.  This is not another fixed moment:
the weights are arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic phase-sum monotonicity in the weight. -/
theorem sum_filter_Ioc_mono_weight {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, p L → f L ≤ g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L :=
  Finset.sum_le_sum (fun L hL =>
    h L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2)

/-- Generic phase-sum strict monotonicity in the weight. -/
theorem sum_filter_Ioc_lt_of_exists_lt {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, p L → f L ≤ g L)
    (hex : ∃ L ∈ Finset.Ioc J K, p L ∧ f L < g L) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) <
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L := by
  obtain ⟨L0, hL0, hp0, hlt⟩ := hex
  exact Finset.sum_lt_sum
    (fun L hL => h L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2)
    ⟨L0, Finset.mem_filter.mpr ⟨hL0, hp0⟩, hlt⟩

/-- Generic phase-sum additivity in the weight. -/
theorem sum_filter_Ioc_add_weight {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L + g L)) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L :=
  Finset.sum_add_distrib

/-- Generic phase-sum homogeneity under constant scaling. -/
theorem sum_filter_Ioc_mul_weight {p : ℕ → Prop} {J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), c * f L) =
      c * ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  (Finset.mul_sum (Finset.filter p (Finset.Ioc J K)) f c).symm


/-- sum_arm1_Ioc_mono_weight. -/
theorem sum_arm1_Ioc_mono_weight {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm1CertThrough r L → f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_mono_weight h

/-- sum_arm1_Ioc_lt_of_exists_lt. -/
theorem sum_arm1_Ioc_lt_of_exists_lt {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm1CertThrough r L → f L ≤ g L)
    (hex : ∃ L ∈ Finset.Ioc J K, Arm1CertThrough r L ∧ f L < g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) < (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_lt_of_exists_lt h hex

/-- sum_arm1_Ioc_add_weight. -/
theorem sum_arm1_Ioc_add_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L + g L)) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_add_weight

/-- sum_arm1_Ioc_mul_weight. -/
theorem sum_arm1_Ioc_mul_weight {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), c * f L) = c * (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_mul_weight


/-- sum_arm2_Ioc_mono_weight. -/
theorem sum_arm2_Ioc_mono_weight {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm2CertThrough r L → f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_mono_weight h

/-- sum_arm2_Ioc_lt_of_exists_lt. -/
theorem sum_arm2_Ioc_lt_of_exists_lt {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm2CertThrough r L → f L ≤ g L)
    (hex : ∃ L ∈ Finset.Ioc J K, Arm2CertThrough r L ∧ f L < g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) < (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_lt_of_exists_lt h hex

/-- sum_arm2_Ioc_add_weight. -/
theorem sum_arm2_Ioc_add_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L + g L)) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_add_weight

/-- sum_arm2_Ioc_mul_weight. -/
theorem sum_arm2_Ioc_mul_weight {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), c * f L) = c * (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_mul_weight


/-- sum_either_Ioc_mono_weight. -/
theorem sum_either_Ioc_mono_weight {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, EitherCertThrough r L → f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_mono_weight h

/-- sum_either_Ioc_lt_of_exists_lt. -/
theorem sum_either_Ioc_lt_of_exists_lt {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, EitherCertThrough r L → f L ≤ g L)
    (hex : ∃ L ∈ Finset.Ioc J K, EitherCertThrough r L ∧ f L < g L) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) < (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_lt_of_exists_lt h hex

/-- sum_either_Ioc_add_weight. -/
theorem sum_either_Ioc_add_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L + g L)) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_add_weight

/-- sum_either_Ioc_mul_weight. -/
theorem sum_either_Ioc_mul_weight {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), c * f L) = c * (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_mul_weight


/-- sum_both_Ioc_mono_weight. -/
theorem sum_both_Ioc_mono_weight {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, BothCertThrough r L → f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_mono_weight h

/-- sum_both_Ioc_lt_of_exists_lt. -/
theorem sum_both_Ioc_lt_of_exists_lt {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, BothCertThrough r L → f L ≤ g L)
    (hex : ∃ L ∈ Finset.Ioc J K, BothCertThrough r L ∧ f L < g L) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) < (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_lt_of_exists_lt h hex

/-- sum_both_Ioc_add_weight. -/
theorem sum_both_Ioc_add_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L + g L)) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_add_weight

/-- sum_both_Ioc_mul_weight. -/
theorem sum_both_Ioc_mul_weight {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), c * f L) = c * (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_mul_weight


/-- sum_neither_Ioc_mono_weight. -/
theorem sum_neither_Ioc_mono_weight {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, NeitherCertThrough r L → f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_mono_weight h

/-- sum_neither_Ioc_lt_of_exists_lt. -/
theorem sum_neither_Ioc_lt_of_exists_lt {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, NeitherCertThrough r L → f L ≤ g L)
    (hex : ∃ L ∈ Finset.Ioc J K, NeitherCertThrough r L ∧ f L < g L) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) < (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_lt_of_exists_lt h hex

/-- sum_neither_Ioc_add_weight. -/
theorem sum_neither_Ioc_add_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L + g L)) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_add_weight

/-- sum_neither_Ioc_mul_weight. -/
theorem sum_neither_Ioc_mul_weight {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), c * f L) = c * (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_mul_weight


/-- sum_exactlyOne_Ioc_mono_weight. -/
theorem sum_exactlyOne_Ioc_mono_weight {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, ExactlyOneCertThrough r L → f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_mono_weight h

/-- sum_exactlyOne_Ioc_lt_of_exists_lt. -/
theorem sum_exactlyOne_Ioc_lt_of_exists_lt {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, ExactlyOneCertThrough r L → f L ≤ g L)
    (hex : ∃ L ∈ Finset.Ioc J K, ExactlyOneCertThrough r L ∧ f L < g L) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) < (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_lt_of_exists_lt h hex

/-- sum_exactlyOne_Ioc_add_weight. -/
theorem sum_exactlyOne_Ioc_add_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L + g L)) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_add_weight

/-- sum_exactlyOne_Ioc_mul_weight. -/
theorem sum_exactlyOne_Ioc_mul_weight {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), c * f L) = c * (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_mul_weight


/-- sum_arm1Only_Ioc_mono_weight. -/
theorem sum_arm1Only_Ioc_mono_weight {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm1OnlyCertThrough r L → f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_mono_weight h

/-- sum_arm1Only_Ioc_lt_of_exists_lt. -/
theorem sum_arm1Only_Ioc_lt_of_exists_lt {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm1OnlyCertThrough r L → f L ≤ g L)
    (hex : ∃ L ∈ Finset.Ioc J K, Arm1OnlyCertThrough r L ∧ f L < g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) < (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_lt_of_exists_lt h hex

/-- sum_arm1Only_Ioc_add_weight. -/
theorem sum_arm1Only_Ioc_add_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L + g L)) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_add_weight

/-- sum_arm1Only_Ioc_mul_weight. -/
theorem sum_arm1Only_Ioc_mul_weight {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), c * f L) = c * (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_mul_weight


/-- sum_arm2Only_Ioc_mono_weight. -/
theorem sum_arm2Only_Ioc_mono_weight {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm2OnlyCertThrough r L → f L ≤ g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_mono_weight h

/-- sum_arm2Only_Ioc_lt_of_exists_lt. -/
theorem sum_arm2Only_Ioc_lt_of_exists_lt {r J K : ℕ} {f g : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm2OnlyCertThrough r L → f L ≤ g L)
    (hex : ∃ L ∈ Finset.Ioc J K, Arm2OnlyCertThrough r L ∧ f L < g L) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) < (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_lt_of_exists_lt h hex

/-- sum_arm2Only_Ioc_add_weight. -/
theorem sum_arm2Only_Ioc_add_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L + g L)) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_add_weight

/-- sum_arm2Only_Ioc_mul_weight. -/
theorem sum_arm2Only_Ioc_mul_weight {r J K c : ℕ} {f : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), c * f L) = c * (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_mul_weight


end B17SlopeTests

#print axioms B17SlopeTests.sum_filter_Ioc_mono_weight
#print axioms B17SlopeTests.sum_both_Ioc_lt_of_exists_lt
#print axioms B17SlopeTests.sum_either_Ioc_add_weight
#print axioms B17SlopeTests.sum_neither_Ioc_mul_weight
