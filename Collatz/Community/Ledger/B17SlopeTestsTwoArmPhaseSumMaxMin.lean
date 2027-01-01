import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumWeightOps

/-!
# B17 slope tests: max/min and truncated difference of phase-sum weights

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices summed an arbitrary
nonnegative weight over each arm phase in a horizon window and
showed those sums monotone, additive and homogeneous in the
weight.  Here, for arbitrary weights `f g : ℕ → ℕ` and each of
the eight phases, the pointwise lattice operations satisfy
`sum (max f g) + sum (min f g) = sum f + sum g` and
`sum (f - g) + sum (min f g) = sum f` (truncated subtraction),
with `sum (min f g) ≤ sum f ≤ sum (max f g)`.  This is not
another fixed moment: the weights are arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic phase-sum max/min identity. -/
theorem sum_filter_Ioc_max_add_min_weight {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), max (f L) (g L)) +
        (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) (g L)) =
      (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) +
        ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), g L := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun L _ => by omega)

/-- Generic phase-sum truncated-difference/min identity. -/
theorem sum_filter_Ioc_sub_add_min_weight {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), (f L - g L)) +
        (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) (g L)) =
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun L _ => by omega)

/-- Generic phase sum of pointwise min is below the left weight sum. -/
theorem sum_filter_Ioc_min_le_left_weight {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), min (f L) (g L)) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L :=
  Finset.sum_le_sum (fun L _ => min_le_left (f L) (g L))

/-- Generic left weight phase sum is below the pointwise max sum. -/
theorem sum_filter_Ioc_left_le_max_weight {p : ℕ → Prop} {J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), max (f L) (g L) :=
  Finset.sum_le_sum (fun L _ => le_max_left (f L) (g L))


/-- sum_arm1_Ioc_max_add_min_weight. -/
theorem sum_arm1_Ioc_max_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) + (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_max_add_min_weight

/-- sum_arm1_Ioc_sub_add_min_weight. -/
theorem sum_arm1_Ioc_sub_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_sub_add_min_weight

/-- sum_arm1_Ioc_min_le_left_weight. -/
theorem sum_arm1_Ioc_min_le_left_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_min_le_left_weight

/-- sum_arm1_Ioc_left_le_max_weight. -/
theorem sum_arm1_Ioc_left_le_max_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) :=
  sum_filter_Ioc_left_le_max_weight


/-- sum_arm2_Ioc_max_add_min_weight. -/
theorem sum_arm2_Ioc_max_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) + (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_max_add_min_weight

/-- sum_arm2_Ioc_sub_add_min_weight. -/
theorem sum_arm2_Ioc_sub_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_sub_add_min_weight

/-- sum_arm2_Ioc_min_le_left_weight. -/
theorem sum_arm2_Ioc_min_le_left_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_min_le_left_weight

/-- sum_arm2_Ioc_left_le_max_weight. -/
theorem sum_arm2_Ioc_left_le_max_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) :=
  sum_filter_Ioc_left_le_max_weight


/-- sum_either_Ioc_max_add_min_weight. -/
theorem sum_either_Ioc_max_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) + (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_max_add_min_weight

/-- sum_either_Ioc_sub_add_min_weight. -/
theorem sum_either_Ioc_sub_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_sub_add_min_weight

/-- sum_either_Ioc_min_le_left_weight. -/
theorem sum_either_Ioc_min_le_left_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_min_le_left_weight

/-- sum_either_Ioc_left_le_max_weight. -/
theorem sum_either_Ioc_left_le_max_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) :=
  sum_filter_Ioc_left_le_max_weight


/-- sum_both_Ioc_max_add_min_weight. -/
theorem sum_both_Ioc_max_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) + (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_max_add_min_weight

/-- sum_both_Ioc_sub_add_min_weight. -/
theorem sum_both_Ioc_sub_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_sub_add_min_weight

/-- sum_both_Ioc_min_le_left_weight. -/
theorem sum_both_Ioc_min_le_left_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_min_le_left_weight

/-- sum_both_Ioc_left_le_max_weight. -/
theorem sum_both_Ioc_left_le_max_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) :=
  sum_filter_Ioc_left_le_max_weight


/-- sum_neither_Ioc_max_add_min_weight. -/
theorem sum_neither_Ioc_max_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) + (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_max_add_min_weight

/-- sum_neither_Ioc_sub_add_min_weight. -/
theorem sum_neither_Ioc_sub_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_sub_add_min_weight

/-- sum_neither_Ioc_min_le_left_weight. -/
theorem sum_neither_Ioc_min_le_left_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_min_le_left_weight

/-- sum_neither_Ioc_left_le_max_weight. -/
theorem sum_neither_Ioc_left_le_max_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) :=
  sum_filter_Ioc_left_le_max_weight


/-- sum_exactlyOne_Ioc_max_add_min_weight. -/
theorem sum_exactlyOne_Ioc_max_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) + (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_max_add_min_weight

/-- sum_exactlyOne_Ioc_sub_add_min_weight. -/
theorem sum_exactlyOne_Ioc_sub_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_sub_add_min_weight

/-- sum_exactlyOne_Ioc_min_le_left_weight. -/
theorem sum_exactlyOne_Ioc_min_le_left_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_min_le_left_weight

/-- sum_exactlyOne_Ioc_left_le_max_weight. -/
theorem sum_exactlyOne_Ioc_left_le_max_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) :=
  sum_filter_Ioc_left_le_max_weight


/-- sum_arm1Only_Ioc_max_add_min_weight. -/
theorem sum_arm1Only_Ioc_max_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) + (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_max_add_min_weight

/-- sum_arm1Only_Ioc_sub_add_min_weight. -/
theorem sum_arm1Only_Ioc_sub_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_sub_add_min_weight

/-- sum_arm1Only_Ioc_min_le_left_weight. -/
theorem sum_arm1Only_Ioc_min_le_left_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_min_le_left_weight

/-- sum_arm1Only_Ioc_left_le_max_weight. -/
theorem sum_arm1Only_Ioc_left_le_max_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) :=
  sum_filter_Ioc_left_le_max_weight


/-- sum_arm2Only_Ioc_max_add_min_weight. -/
theorem sum_arm2Only_Ioc_max_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) + (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) + (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), g L) :=
  sum_filter_Ioc_max_add_min_weight

/-- sum_arm2Only_Ioc_sub_add_min_weight. -/
theorem sum_arm2Only_Ioc_sub_add_min_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), (f L - g L)) + (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) = (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_sub_add_min_weight

/-- sum_arm2Only_Ioc_min_le_left_weight. -/
theorem sum_arm2Only_Ioc_min_le_left_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), min (f L) (g L)) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) :=
  sum_filter_Ioc_min_le_left_weight

/-- sum_arm2Only_Ioc_left_le_max_weight. -/
theorem sum_arm2Only_Ioc_left_le_max_weight {r J K : ℕ} {f g : ℕ → ℕ} :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), max (f L) (g L)) :=
  sum_filter_Ioc_left_le_max_weight


end B17SlopeTests

#print axioms B17SlopeTests.sum_filter_Ioc_max_add_min_weight
#print axioms B17SlopeTests.sum_both_Ioc_sub_add_min_weight
#print axioms B17SlopeTests.sum_either_Ioc_min_le_left_weight
#print axioms B17SlopeTests.sum_neither_Ioc_left_le_max_weight
