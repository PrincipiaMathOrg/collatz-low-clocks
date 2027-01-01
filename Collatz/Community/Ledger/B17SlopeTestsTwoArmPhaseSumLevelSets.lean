import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumLayerCake

/-!
# B17 slope tests: exact level-set counts of weighted phase sums

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices summed an arbitrary
nonnegative weight over each arm phase in a horizon window and
gave the layer-cake (threshold-count) form.  Here the exact
level sets are counted: the threshold count at `t` splits as
the threshold count at `t + 1` plus the number of phase clocks
with weight exactly `t`; for a weight bounded by `M` on a
phase, the phase sum is the sum over levels `t = 0, …, M` of
`t` times the exact level count, the exact level counts sum
to the phase cardinality, and exact level counts above the
bound vanish.  This is not another fixed moment: the weight
is arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic: a threshold count splits into the next threshold
count plus the exact level count. -/
theorem card_threshold_succ_add_card_eq_filter_Ioc {p : ℕ → Prop}
    {J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t + 1 ≤ f L)).card +
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L = t)).card =
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)).card := by
  have hset : (Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L) =
      (Finset.filter p (Finset.Ioc J K)).filter
          (fun L => t + 1 ≤ f L) ∪
        (Finset.filter p (Finset.Ioc J K)).filter
          (fun L => f L = t) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hL, ht⟩
      by_cases h : t + 1 ≤ f L
      · exact Or.inl ⟨hL, h⟩
      · exact Or.inr ⟨hL, by omega⟩
    · rintro (⟨hL, h⟩ | ⟨hL, h⟩)
      · exact ⟨hL, by omega⟩
      · exact ⟨hL, by omega⟩
  have hdisj : Disjoint
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t + 1 ≤ f L))
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L = t)) := by
    rw [Finset.disjoint_left]
    intro L hL hL'
    simp only [Finset.mem_filter] at hL hL'
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj]

/-- Generic: a bounded weighted phase sum is the sum over
exact levels of level times exact level count. -/
theorem sum_filter_Ioc_eq_sum_mul_card_eq {p : ℕ → Prop} {J K M : ℕ}
    {f : ℕ → ℕ}
    (hM : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) =
      ∑ t ∈ Finset.Icc 0 M,
        t * ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => f L = t)).card := by
  have hmaps : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ∈ Finset.Icc 0 M := by
    intro L hL
    simp only [Finset.mem_Icc]
    exact ⟨Nat.zero_le (f L), hM L hL⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (s := Finset.filter p (Finset.Ioc J K)) (t := Finset.Icc 0 M)
    (g := f) (f := f)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_congr rfl (g := fun _ => t)
    (fun L hL => by
      simp only [Finset.mem_filter] at hL
      exact hL.2)]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Generic: exact level counts of a bounded weight sum to
the phase cardinality. -/
theorem sum_card_eq_filter_Ioc {p : ℕ → Prop} {J K M : ℕ}
    {f : ℕ → ℕ}
    (hM : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ t ∈ Finset.Icc 0 M,
        ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => f L = t)).card) =
      (Finset.filter p (Finset.Ioc J K)).card := by
  have hmaps : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L ∈ Finset.Icc 0 M := by
    intro L hL
    simp only [Finset.mem_Icc]
    exact ⟨Nat.zero_le (f L), hM L hL⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (s := Finset.filter p (Finset.Ioc J K)) (t := Finset.Icc 0 M)
    (g := f) (f := fun _ => (1 : ℕ))
  calc (∑ t ∈ Finset.Icc 0 M,
          ((Finset.filter p (Finset.Ioc J K)).filter
            (fun L => f L = t)).card)
      = ∑ t ∈ Finset.Icc 0 M,
          ∑ L ∈ (Finset.filter p (Finset.Ioc J K)).filter
            (fun L => f L = t), (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro t _
        simp
    _ = ∑ L ∈ Finset.filter p (Finset.Ioc J K), (1 : ℕ) := hfiber
    _ = (Finset.filter p (Finset.Ioc J K)).card :=
        (Finset.card_eq_sum_ones _).symm

/-- Generic: exact level counts above a weight bound vanish. -/
theorem card_eq_eq_zero_of_bound_lt_filter_Ioc {p : ℕ → Prop}
    {J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M)
    (h : M < t) :
    ((Finset.filter p (Finset.Ioc J K)).filter
      (fun L => f L = t)).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.filter_false_of_mem
  intro L hL ht
  have := hM L hL
  omega


/-- card_threshold_succ_add_card_eq_arm1_Ioc. -/
theorem card_threshold_succ_add_card_eq_arm1_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card + ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_threshold_succ_add_card_eq_filter_Ioc

/-- sum_arm1_Ioc_eq_sum_mul_card_eq. -/
theorem sum_arm1_Ioc_eq_sum_mul_card_eq {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 0 M, t * ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card :=
  sum_filter_Ioc_eq_sum_mul_card_eq hM

/-- sum_card_eq_arm1_Ioc. -/
theorem sum_card_eq_arm1_Ioc {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ t ∈ Finset.Icc 0 M, ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card) = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_eq_filter_Ioc hM

/-- card_eq_eq_zero_of_bound_lt_arm1_Ioc. -/
theorem card_eq_eq_zero_of_bound_lt_arm1_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = 0 :=
  card_eq_eq_zero_of_bound_lt_filter_Ioc hM h


/-- card_threshold_succ_add_card_eq_arm2_Ioc. -/
theorem card_threshold_succ_add_card_eq_arm2_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card + ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_threshold_succ_add_card_eq_filter_Ioc

/-- sum_arm2_Ioc_eq_sum_mul_card_eq. -/
theorem sum_arm2_Ioc_eq_sum_mul_card_eq {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 0 M, t * ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card :=
  sum_filter_Ioc_eq_sum_mul_card_eq hM

/-- sum_card_eq_arm2_Ioc. -/
theorem sum_card_eq_arm2_Ioc {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ t ∈ Finset.Icc 0 M, ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card) = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_eq_filter_Ioc hM

/-- card_eq_eq_zero_of_bound_lt_arm2_Ioc. -/
theorem card_eq_eq_zero_of_bound_lt_arm2_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = 0 :=
  card_eq_eq_zero_of_bound_lt_filter_Ioc hM h


/-- card_threshold_succ_add_card_eq_either_Ioc. -/
theorem card_threshold_succ_add_card_eq_either_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card + ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_threshold_succ_add_card_eq_filter_Ioc

/-- sum_either_Ioc_eq_sum_mul_card_eq. -/
theorem sum_either_Ioc_eq_sum_mul_card_eq {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 0 M, t * ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card :=
  sum_filter_Ioc_eq_sum_mul_card_eq hM

/-- sum_card_eq_either_Ioc. -/
theorem sum_card_eq_either_Ioc {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ t ∈ Finset.Icc 0 M, ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card) = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_eq_filter_Ioc hM

/-- card_eq_eq_zero_of_bound_lt_either_Ioc. -/
theorem card_eq_eq_zero_of_bound_lt_either_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = 0 :=
  card_eq_eq_zero_of_bound_lt_filter_Ioc hM h


/-- card_threshold_succ_add_card_eq_both_Ioc. -/
theorem card_threshold_succ_add_card_eq_both_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card + ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_threshold_succ_add_card_eq_filter_Ioc

/-- sum_both_Ioc_eq_sum_mul_card_eq. -/
theorem sum_both_Ioc_eq_sum_mul_card_eq {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 0 M, t * ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card :=
  sum_filter_Ioc_eq_sum_mul_card_eq hM

/-- sum_card_eq_both_Ioc. -/
theorem sum_card_eq_both_Ioc {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ t ∈ Finset.Icc 0 M, ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card) = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_eq_filter_Ioc hM

/-- card_eq_eq_zero_of_bound_lt_both_Ioc. -/
theorem card_eq_eq_zero_of_bound_lt_both_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = 0 :=
  card_eq_eq_zero_of_bound_lt_filter_Ioc hM h


/-- card_threshold_succ_add_card_eq_neither_Ioc. -/
theorem card_threshold_succ_add_card_eq_neither_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card + ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_threshold_succ_add_card_eq_filter_Ioc

/-- sum_neither_Ioc_eq_sum_mul_card_eq. -/
theorem sum_neither_Ioc_eq_sum_mul_card_eq {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 0 M, t * ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card :=
  sum_filter_Ioc_eq_sum_mul_card_eq hM

/-- sum_card_eq_neither_Ioc. -/
theorem sum_card_eq_neither_Ioc {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ t ∈ Finset.Icc 0 M, ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card) = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_eq_filter_Ioc hM

/-- card_eq_eq_zero_of_bound_lt_neither_Ioc. -/
theorem card_eq_eq_zero_of_bound_lt_neither_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = 0 :=
  card_eq_eq_zero_of_bound_lt_filter_Ioc hM h


/-- card_threshold_succ_add_card_eq_exactlyOne_Ioc. -/
theorem card_threshold_succ_add_card_eq_exactlyOne_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card + ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_threshold_succ_add_card_eq_filter_Ioc

/-- sum_exactlyOne_Ioc_eq_sum_mul_card_eq. -/
theorem sum_exactlyOne_Ioc_eq_sum_mul_card_eq {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 0 M, t * ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card :=
  sum_filter_Ioc_eq_sum_mul_card_eq hM

/-- sum_card_eq_exactlyOne_Ioc. -/
theorem sum_card_eq_exactlyOne_Ioc {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ t ∈ Finset.Icc 0 M, ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card) = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_eq_filter_Ioc hM

/-- card_eq_eq_zero_of_bound_lt_exactlyOne_Ioc. -/
theorem card_eq_eq_zero_of_bound_lt_exactlyOne_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = 0 :=
  card_eq_eq_zero_of_bound_lt_filter_Ioc hM h


/-- card_threshold_succ_add_card_eq_arm1Only_Ioc. -/
theorem card_threshold_succ_add_card_eq_arm1Only_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card + ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_threshold_succ_add_card_eq_filter_Ioc

/-- sum_arm1Only_Ioc_eq_sum_mul_card_eq. -/
theorem sum_arm1Only_Ioc_eq_sum_mul_card_eq {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 0 M, t * ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card :=
  sum_filter_Ioc_eq_sum_mul_card_eq hM

/-- sum_card_eq_arm1Only_Ioc. -/
theorem sum_card_eq_arm1Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ t ∈ Finset.Icc 0 M, ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card) = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_eq_filter_Ioc hM

/-- card_eq_eq_zero_of_bound_lt_arm1Only_Ioc. -/
theorem card_eq_eq_zero_of_bound_lt_arm1Only_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = 0 :=
  card_eq_eq_zero_of_bound_lt_filter_Ioc hM h


/-- card_threshold_succ_add_card_eq_arm2Only_Ioc. -/
theorem card_threshold_succ_add_card_eq_arm2Only_Ioc {r J K t : ℕ}
    {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card + ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  card_threshold_succ_add_card_eq_filter_Ioc

/-- sum_arm2Only_Ioc_eq_sum_mul_card_eq. -/
theorem sum_arm2Only_Ioc_eq_sum_mul_card_eq {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 0 M, t * ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card :=
  sum_filter_Ioc_eq_sum_mul_card_eq hM

/-- sum_card_eq_arm2Only_Ioc. -/
theorem sum_card_eq_arm2Only_Ioc {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ t ∈ Finset.Icc 0 M, ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card) = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  sum_card_eq_filter_Ioc hM

/-- card_eq_eq_zero_of_bound_lt_arm2Only_Ioc. -/
theorem card_eq_eq_zero_of_bound_lt_arm2Only_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = 0 :=
  card_eq_eq_zero_of_bound_lt_filter_Ioc hM h


#print axioms card_threshold_succ_add_card_eq_filter_Ioc
#print axioms sum_filter_Ioc_eq_sum_mul_card_eq
#print axioms sum_card_eq_filter_Ioc
#print axioms card_eq_eq_zero_of_bound_lt_filter_Ioc
#print axioms sum_both_Ioc_eq_sum_mul_card_eq

end B17SlopeTests
