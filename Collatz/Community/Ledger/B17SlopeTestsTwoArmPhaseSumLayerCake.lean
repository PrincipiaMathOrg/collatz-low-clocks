import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumThreshold

/-!
# B17 slope tests: layer-cake form of weighted phase sums

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices summed an arbitrary
nonnegative weight over each arm phase in a horizon window and
bounded threshold counts.  Here, for an arbitrary weight
`f : ℕ → ℕ` bounded by `M` on a phase, the phase sum is exactly
the layer-cake sum over thresholds `t = 1, …, M` of the number
of phase clocks with `t ≤ f L`; threshold counts are antitone
in `t`, the `t = 0` count is the whole phase, and counts above
the bound vanish.  This is not another fixed moment: the weight
is arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic layer-cake identity for a weighted phase sum. -/
theorem sum_filter_Ioc_eq_sum_card_threshold {p : ℕ → Prop} {J K M : ℕ}
    {f : ℕ → ℕ}
    (hM : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L) =
      ∑ t ∈ Finset.Icc 1 M,
        ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => t ≤ f L)).card := by
  have hf : ∀ L ∈ Finset.filter p (Finset.Ioc J K),
      f L = ∑ t ∈ Finset.Icc 1 M, (if t ≤ f L then 1 else 0) := by
    intro L hL
    have hle := hM L hL
    rw [← Finset.card_filter]
    have hset : (Finset.Icc 1 M).filter (fun t => t ≤ f L) =
        Finset.Icc 1 (f L) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hset, Nat.card_Icc]
    omega
  calc (∑ L ∈ (Finset.filter p (Finset.Ioc J K)), f L)
      = ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
          ∑ t ∈ Finset.Icc 1 M, (if t ≤ f L then 1 else 0) :=
        Finset.sum_congr rfl hf
    _ = ∑ t ∈ Finset.Icc 1 M,
          ∑ L ∈ (Finset.filter p (Finset.Ioc J K)),
            (if t ≤ f L then 1 else 0) := Finset.sum_comm
    _ = ∑ t ∈ Finset.Icc 1 M,
          ((Finset.filter p (Finset.Ioc J K)).filter
            (fun L => t ≤ f L)).card := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.card_filter]

/-- Generic: threshold counts are antitone in the threshold. -/
theorem card_threshold_antitone_filter_Ioc {p : ℕ → Prop} {J K s t : ℕ}
    {f : ℕ → ℕ} (h : s ≤ t) :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)).card ≤
      ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => s ≤ f L)).card :=
  Finset.card_le_card (fun L hL => by
    simp only [Finset.mem_filter] at hL ⊢
    exact ⟨hL.1, le_trans h hL.2⟩)

/-- Generic: the threshold-zero count is the whole phase. -/
theorem card_threshold_zero_filter_Ioc {p : ℕ → Prop} {J K : ℕ}
    {f : ℕ → ℕ} :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => 0 ≤ f L)).card =
      (Finset.filter p (Finset.Ioc J K)).card := by
  rw [Finset.filter_true_of_mem (fun L _ => Nat.zero_le (f L))]

/-- Generic: threshold counts above a weight bound vanish. -/
theorem card_threshold_eq_zero_of_bound_lt_filter_Ioc {p : ℕ → Prop}
    {J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M)
    (h : M < t) :
    ((Finset.filter p (Finset.Ioc J K)).filter
      (fun L => t ≤ f L)).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.filter_false_of_mem
  intro L hL ht
  have := hM L hL
  omega


/-- sum_arm1_Ioc_eq_sum_card_threshold. -/
theorem sum_arm1_Ioc_eq_sum_card_threshold {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 1 M, ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  sum_filter_Ioc_eq_sum_card_threshold hM

/-- card_threshold_antitone_arm1_Ioc. -/
theorem card_threshold_antitone_arm1_Ioc {r J K s t : ℕ} {f : ℕ → ℕ}
    (h : s ≤ t) :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  card_threshold_antitone_filter_Ioc h

/-- card_threshold_zero_arm1_Ioc. -/
theorem card_threshold_zero_arm1_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => 0 ≤ f L)).card = (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).card :=
  card_threshold_zero_filter_Ioc

/-- card_threshold_eq_zero_of_bound_lt_arm1_Ioc. -/
theorem card_threshold_eq_zero_of_bound_lt_arm1_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_bound_lt_filter_Ioc hM h


/-- sum_arm2_Ioc_eq_sum_card_threshold. -/
theorem sum_arm2_Ioc_eq_sum_card_threshold {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 1 M, ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  sum_filter_Ioc_eq_sum_card_threshold hM

/-- card_threshold_antitone_arm2_Ioc. -/
theorem card_threshold_antitone_arm2_Ioc {r J K s t : ℕ} {f : ℕ → ℕ}
    (h : s ≤ t) :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  card_threshold_antitone_filter_Ioc h

/-- card_threshold_zero_arm2_Ioc. -/
theorem card_threshold_zero_arm2_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => 0 ≤ f L)).card = (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).card :=
  card_threshold_zero_filter_Ioc

/-- card_threshold_eq_zero_of_bound_lt_arm2_Ioc. -/
theorem card_threshold_eq_zero_of_bound_lt_arm2_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_bound_lt_filter_Ioc hM h


/-- sum_either_Ioc_eq_sum_card_threshold. -/
theorem sum_either_Ioc_eq_sum_card_threshold {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 1 M, ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  sum_filter_Ioc_eq_sum_card_threshold hM

/-- card_threshold_antitone_either_Ioc. -/
theorem card_threshold_antitone_either_Ioc {r J K s t : ℕ} {f : ℕ → ℕ}
    (h : s ≤ t) :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  card_threshold_antitone_filter_Ioc h

/-- card_threshold_zero_either_Ioc. -/
theorem card_threshold_zero_either_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => 0 ≤ f L)).card = (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).card :=
  card_threshold_zero_filter_Ioc

/-- card_threshold_eq_zero_of_bound_lt_either_Ioc. -/
theorem card_threshold_eq_zero_of_bound_lt_either_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_bound_lt_filter_Ioc hM h


/-- sum_both_Ioc_eq_sum_card_threshold. -/
theorem sum_both_Ioc_eq_sum_card_threshold {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 1 M, ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  sum_filter_Ioc_eq_sum_card_threshold hM

/-- card_threshold_antitone_both_Ioc. -/
theorem card_threshold_antitone_both_Ioc {r J K s t : ℕ} {f : ℕ → ℕ}
    (h : s ≤ t) :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  card_threshold_antitone_filter_Ioc h

/-- card_threshold_zero_both_Ioc. -/
theorem card_threshold_zero_both_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => 0 ≤ f L)).card = (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).card :=
  card_threshold_zero_filter_Ioc

/-- card_threshold_eq_zero_of_bound_lt_both_Ioc. -/
theorem card_threshold_eq_zero_of_bound_lt_both_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_bound_lt_filter_Ioc hM h


/-- sum_neither_Ioc_eq_sum_card_threshold. -/
theorem sum_neither_Ioc_eq_sum_card_threshold {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 1 M, ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  sum_filter_Ioc_eq_sum_card_threshold hM

/-- card_threshold_antitone_neither_Ioc. -/
theorem card_threshold_antitone_neither_Ioc {r J K s t : ℕ} {f : ℕ → ℕ}
    (h : s ≤ t) :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  card_threshold_antitone_filter_Ioc h

/-- card_threshold_zero_neither_Ioc. -/
theorem card_threshold_zero_neither_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => 0 ≤ f L)).card = (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).card :=
  card_threshold_zero_filter_Ioc

/-- card_threshold_eq_zero_of_bound_lt_neither_Ioc. -/
theorem card_threshold_eq_zero_of_bound_lt_neither_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_bound_lt_filter_Ioc hM h


/-- sum_exactlyOne_Ioc_eq_sum_card_threshold. -/
theorem sum_exactlyOne_Ioc_eq_sum_card_threshold {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 1 M, ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  sum_filter_Ioc_eq_sum_card_threshold hM

/-- card_threshold_antitone_exactlyOne_Ioc. -/
theorem card_threshold_antitone_exactlyOne_Ioc {r J K s t : ℕ} {f : ℕ → ℕ}
    (h : s ≤ t) :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  card_threshold_antitone_filter_Ioc h

/-- card_threshold_zero_exactlyOne_Ioc. -/
theorem card_threshold_zero_exactlyOne_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => 0 ≤ f L)).card = (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).card :=
  card_threshold_zero_filter_Ioc

/-- card_threshold_eq_zero_of_bound_lt_exactlyOne_Ioc. -/
theorem card_threshold_eq_zero_of_bound_lt_exactlyOne_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_bound_lt_filter_Ioc hM h


/-- sum_arm1Only_Ioc_eq_sum_card_threshold. -/
theorem sum_arm1Only_Ioc_eq_sum_card_threshold {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 1 M, ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  sum_filter_Ioc_eq_sum_card_threshold hM

/-- card_threshold_antitone_arm1Only_Ioc. -/
theorem card_threshold_antitone_arm1Only_Ioc {r J K s t : ℕ} {f : ℕ → ℕ}
    (h : s ≤ t) :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  card_threshold_antitone_filter_Ioc h

/-- card_threshold_zero_arm1Only_Ioc. -/
theorem card_threshold_zero_arm1Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => 0 ≤ f L)).card = (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  card_threshold_zero_filter_Ioc

/-- card_threshold_eq_zero_of_bound_lt_arm1Only_Ioc. -/
theorem card_threshold_eq_zero_of_bound_lt_arm1Only_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_bound_lt_filter_Ioc hM h


/-- sum_arm2Only_Ioc_eq_sum_card_threshold. -/
theorem sum_arm2Only_Ioc_eq_sum_card_threshold {r J K M : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    (∑ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L) = ∑ t ∈ Finset.Icc 1 M, ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card :=
  sum_filter_Ioc_eq_sum_card_threshold hM

/-- card_threshold_antitone_arm2Only_Ioc. -/
theorem card_threshold_antitone_arm2Only_Ioc {r J K s t : ℕ} {f : ℕ → ℕ}
    (h : s ≤ t) :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card ≤ ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => s ≤ f L)).card :=
  card_threshold_antitone_filter_Ioc h

/-- card_threshold_zero_arm2Only_Ioc. -/
theorem card_threshold_zero_arm2Only_Ioc {r J K : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => 0 ≤ f L)).card = (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).card :=
  card_threshold_zero_filter_Ioc

/-- card_threshold_eq_zero_of_bound_lt_arm2Only_Ioc. -/
theorem card_threshold_eq_zero_of_bound_lt_arm2Only_Ioc {r J K M t : ℕ}
    {f : ℕ → ℕ} (hM : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) (h : M < t) :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = 0 :=
  card_threshold_eq_zero_of_bound_lt_filter_Ioc hM h


end B17SlopeTests
