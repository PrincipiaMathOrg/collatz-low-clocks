import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumSplit

/-!
# B17 slope tests: weighted phase sums are sandwiched by phase cardinalities

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices summed an arbitrary
nonnegative weight `f : ℕ → ℕ` over each arm phase in a horizon
window, split those sums at intermediate clocks, and showed
monotonicity under window widening.  Here each phase sum is
sandwiched between the phase cardinality times any pointwise
lower bound and the phase cardinality times any pointwise upper
bound for `f` on that phase; constant weights recover the
cardinality (times the constant), and the unit weight recovers
the phase duration cards exactly.  This is not another fixed
moment: `f` is arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic phase-sum upper bound: cardinality times a pointwise bound. -/
theorem sum_filter_Ioc_le_card_mul {p : ℕ → Prop} {J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, p L → f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) ≤
      (Finset.filter p (Finset.Ioc J K)).card * M := by
  have := Finset.sum_le_card_nsmul (Finset.filter p (Finset.Ioc J K)) f M
    (fun L hL => h L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2)
  rwa [smul_eq_mul] at this

/-- Generic phase-sum lower bound: cardinality times a pointwise bound. -/
theorem card_mul_le_sum_filter_Ioc {p : ℕ → Prop} {J K m : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, p L → m ≤ f L) :
    (Finset.filter p (Finset.Ioc J K)).card * m ≤
      ∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L := by
  have := Finset.card_nsmul_le_sum (Finset.filter p (Finset.Ioc J K)) f m
    (fun L hL => h L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2)
  rwa [smul_eq_mul] at this

/-- Generic constant-weight phase sum. -/
theorem sum_filter_Ioc_const {p : ℕ → Prop} {J K c : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), c) =
      (Finset.filter p (Finset.Ioc J K)).card * c := by
  rw [Finset.sum_const, smul_eq_mul]

/-- Generic unit-weight phase sum recovers the phase cardinality. -/
theorem sum_filter_Ioc_one_eq_card {p : ℕ → Prop} {J K : ℕ} :
    (∑ _L ∈ (Finset.filter p (Finset.Ioc J K)), 1) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  rw [sum_filter_Ioc_const, mul_one]


/-- sum_arm1_Ioc_le_card_mul. -/
theorem sum_arm1_Ioc_le_card_mul {r J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm1CertThrough r L → f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_filter_Ioc_le_card_mul h

/-- card_mul_le_sum_arm1_Ioc. -/
theorem card_mul_le_sum_arm1_Ioc {r J K m : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm1CertThrough r L → m ≤ f L) :
    (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card * m ≤ ∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L :=
  card_mul_le_sum_filter_Ioc h

/-- sum_arm2_Ioc_le_card_mul. -/
theorem sum_arm2_Ioc_le_card_mul {r J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm2CertThrough r L → f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_filter_Ioc_le_card_mul h

/-- card_mul_le_sum_arm2_Ioc. -/
theorem card_mul_le_sum_arm2_Ioc {r J K m : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm2CertThrough r L → m ≤ f L) :
    (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card * m ≤ ∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L :=
  card_mul_le_sum_filter_Ioc h

/-- sum_either_Ioc_le_card_mul. -/
theorem sum_either_Ioc_le_card_mul {r J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, EitherCertThrough r L → f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_filter_Ioc_le_card_mul h

/-- card_mul_le_sum_either_Ioc. -/
theorem card_mul_le_sum_either_Ioc {r J K m : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, EitherCertThrough r L → m ≤ f L) :
    (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card * m ≤ ∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L :=
  card_mul_le_sum_filter_Ioc h

/-- sum_both_Ioc_le_card_mul. -/
theorem sum_both_Ioc_le_card_mul {r J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, BothCertThrough r L → f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_filter_Ioc_le_card_mul h

/-- card_mul_le_sum_both_Ioc. -/
theorem card_mul_le_sum_both_Ioc {r J K m : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, BothCertThrough r L → m ≤ f L) :
    (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card * m ≤ ∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L :=
  card_mul_le_sum_filter_Ioc h

/-- sum_neither_Ioc_le_card_mul. -/
theorem sum_neither_Ioc_le_card_mul {r J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, NeitherCertThrough r L → f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_filter_Ioc_le_card_mul h

/-- card_mul_le_sum_neither_Ioc. -/
theorem card_mul_le_sum_neither_Ioc {r J K m : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, NeitherCertThrough r L → m ≤ f L) :
    (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card * m ≤ ∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L :=
  card_mul_le_sum_filter_Ioc h

/-- sum_exactlyOne_Ioc_le_card_mul. -/
theorem sum_exactlyOne_Ioc_le_card_mul {r J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, ExactlyOneCertThrough r L → f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_filter_Ioc_le_card_mul h

/-- card_mul_le_sum_exactlyOne_Ioc. -/
theorem card_mul_le_sum_exactlyOne_Ioc {r J K m : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, ExactlyOneCertThrough r L → m ≤ f L) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card * m ≤ ∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L :=
  card_mul_le_sum_filter_Ioc h

/-- sum_arm1Only_Ioc_le_card_mul. -/
theorem sum_arm1Only_Ioc_le_card_mul {r J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm1OnlyCertThrough r L → f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_filter_Ioc_le_card_mul h

/-- card_mul_le_sum_arm1Only_Ioc. -/
theorem card_mul_le_sum_arm1Only_Ioc {r J K m : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm1OnlyCertThrough r L → m ≤ f L) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card * m ≤ ∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  card_mul_le_sum_filter_Ioc h

/-- sum_arm2Only_Ioc_le_card_mul. -/
theorem sum_arm2Only_Ioc_le_card_mul {r J K M : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm2OnlyCertThrough r L → f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * M :=
  sum_filter_Ioc_le_card_mul h

/-- card_mul_le_sum_arm2Only_Ioc. -/
theorem card_mul_le_sum_arm2Only_Ioc {r J K m : ℕ} {f : ℕ → ℕ}
    (h : ∀ L ∈ Finset.Ioc J K, Arm2OnlyCertThrough r L → m ≤ f L) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card * m ≤ ∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L :=
  card_mul_le_sum_filter_Ioc h

/-- Concrete-parameter both-phase sandwich. -/
theorem sum_both_Ioc_sandwich_param {low t J K m M : ℕ} {f : ℕ → ℕ}
    (hm : ∀ L ∈ Finset.Ioc J K,
      BothCertThrough (230 + 256 * low + 65536 * t) L → m ≤ f L)
    (hM : ∀ L ∈ Finset.Ioc J K,
      BothCertThrough (230 + 256 * low + 65536 * t) L → f L ≤ M) :
    (Finset.filter (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L) (Finset.Ioc J K)).card * m ≤ (∑ L ∈ (Finset.filter (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L) (Finset.Ioc J K)), f L) ∧
      (∑ L ∈ (Finset.filter (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L) (Finset.Ioc J K)), f L) ≤ (Finset.filter (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L) (Finset.Ioc J K)).card * M :=
  ⟨card_mul_le_sum_both_Ioc hm, sum_both_Ioc_le_card_mul hM⟩

end B17SlopeTests
