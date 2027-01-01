import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhaseSumLevelSets

/-!
# B17 slope tests: distribution identities for weighted phase counts

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices counted exact level sets of
an arbitrary nonnegative weight over each arm phase in a
horizon window.  Here the distribution function is recovered
from the exact levels: for a weight bounded by `M` on a phase,
the threshold count at `t` is the sum of exact level counts
over `t, …, M`; the exact level count at `t` is the threshold
count at `t` minus that at `t + 1`; and the counts below /
at-or-below `t` are the sums of exact level counts over
`0, …, t - 1` / `0, …, t`.  This is not another fixed moment:
the weight is arbitrary.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Generic fiber count: exact level counts over a finset of
levels containing every value sum to the cardinality. -/
theorem sum_card_eq_eq_card {s T : Finset ℕ} {f : ℕ → ℕ}
    (hmaps : ∀ L ∈ s, f L ∈ T) :
    (∑ t ∈ T, (s.filter (fun L => f L = t)).card) = s.card := by
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (s := s) (t := T) (g := f) (f := fun _ => (1 : ℕ))
  calc (∑ t ∈ T, (s.filter (fun L => f L = t)).card)
      = ∑ t ∈ T, ∑ L ∈ s.filter (fun L => f L = t), (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro t _
        simp
    _ = ∑ L ∈ s, (1 : ℕ) := hfiber
    _ = s.card := (Finset.card_eq_sum_ones _).symm

/-- Generic: a bounded threshold count is the sum of exact
level counts from the threshold to the bound. -/
theorem card_threshold_eq_sum_card_eq_Icc_filter_Ioc {p : ℕ → Prop}
    {J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ Finset.filter p (Finset.Ioc J K), f L ≤ M) :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L)).card =
      ∑ s ∈ Finset.Icc t M,
        ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => f L = s)).card := by
  have hmaps : ∀ L ∈ (Finset.filter p (Finset.Ioc J K)).filter
        (fun L => t ≤ f L), f L ∈ Finset.Icc t M := by
    intro L hL
    obtain ⟨hL1, hL2⟩ := Finset.mem_filter.mp hL
    simp only [Finset.mem_Icc]
    exact ⟨hL2, hM L hL1⟩
  rw [← sum_card_eq_eq_card hmaps]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_Icc] at hs
  congr 1
  ext L
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hL, _⟩, h⟩
    exact ⟨hL, h⟩
  · rintro ⟨hL, h⟩
    exact ⟨⟨hL, by omega⟩, h⟩

/-- Generic: an exact level count is the drop of the
threshold count across that level. -/
theorem card_eq_eq_card_threshold_sub_succ_filter_Ioc {p : ℕ → Prop}
    {J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L = t)).card =
      ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => t ≤ f L)).card -
        ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => t + 1 ≤ f L)).card := by
  have h := card_threshold_succ_add_card_eq_filter_Ioc
    (p := p) (J := J) (K := K) (t := t) (f := f)
  omega

/-- Generic: the count below `t` is the sum of exact level
counts over `0, …, t - 1`. -/
theorem card_lt_eq_sum_card_eq_Ico_filter_Ioc {p : ℕ → Prop}
    {J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L < t)).card =
      ∑ s ∈ Finset.Ico 0 t,
        ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => f L = s)).card := by
  have hmaps : ∀ L ∈ (Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L < t), f L ∈ Finset.Ico 0 t := by
    intro L hL
    simp only [Finset.mem_filter] at hL
    simp only [Finset.mem_Ico]
    exact ⟨Nat.zero_le (f L), hL.2⟩
  rw [← sum_card_eq_eq_card hmaps]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_Ico] at hs
  congr 1
  ext L
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hL, _⟩, h⟩
    exact ⟨hL, h⟩
  · rintro ⟨hL, h⟩
    exact ⟨⟨hL, by omega⟩, h⟩

/-- Generic: the count at or below `t` is the sum of exact
level counts over `0, …, t`. -/
theorem card_le_eq_sum_card_eq_Icc_filter_Ioc {p : ℕ → Prop}
    {J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L ≤ t)).card =
      ∑ s ∈ Finset.Icc 0 t,
        ((Finset.filter p (Finset.Ioc J K)).filter
          (fun L => f L = s)).card := by
  have hmaps : ∀ L ∈ (Finset.filter p (Finset.Ioc J K)).filter
        (fun L => f L ≤ t), f L ∈ Finset.Icc 0 t := by
    intro L hL
    simp only [Finset.mem_filter] at hL
    simp only [Finset.mem_Icc]
    exact ⟨Nat.zero_le (f L), hL.2⟩
  rw [← sum_card_eq_eq_card hmaps]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_Icc] at hs
  congr 1
  ext L
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hL, _⟩, h⟩
    exact ⟨hL, h⟩
  · rintro ⟨hL, h⟩
    exact ⟨⟨hL, by omega⟩, h⟩


/-- card_threshold_arm1_Ioc_eq_sum_card_eq_Icc. -/
theorem card_threshold_arm1_Ioc_eq_sum_card_eq_Icc {r J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = ∑ s ∈ Finset.Icc t M, ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_threshold_eq_sum_card_eq_Icc_filter_Ioc hM

/-- card_eq_arm1_Ioc_eq_card_threshold_sub_succ. -/
theorem card_eq_arm1_Ioc_eq_card_threshold_sub_succ {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card - ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card :=
  card_eq_eq_card_threshold_sub_succ_filter_Ioc

/-- card_lt_arm1_Ioc_eq_sum_card_eq_Ico. -/
theorem card_lt_arm1_Ioc_eq_sum_card_eq_Ico {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card = ∑ s ∈ Finset.Ico 0 t, ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_lt_eq_sum_card_eq_Ico_filter_Ioc

/-- card_le_arm1_Ioc_eq_sum_card_eq_Icc. -/
theorem card_le_arm1_Ioc_eq_sum_card_eq_Icc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card = ∑ s ∈ Finset.Icc 0 t, ((Finset.filter (fun L => Arm1CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_le_eq_sum_card_eq_Icc_filter_Ioc

/-- card_threshold_arm2_Ioc_eq_sum_card_eq_Icc. -/
theorem card_threshold_arm2_Ioc_eq_sum_card_eq_Icc {r J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = ∑ s ∈ Finset.Icc t M, ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_threshold_eq_sum_card_eq_Icc_filter_Ioc hM

/-- card_eq_arm2_Ioc_eq_card_threshold_sub_succ. -/
theorem card_eq_arm2_Ioc_eq_card_threshold_sub_succ {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card - ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card :=
  card_eq_eq_card_threshold_sub_succ_filter_Ioc

/-- card_lt_arm2_Ioc_eq_sum_card_eq_Ico. -/
theorem card_lt_arm2_Ioc_eq_sum_card_eq_Ico {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card = ∑ s ∈ Finset.Ico 0 t, ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_lt_eq_sum_card_eq_Ico_filter_Ioc

/-- card_le_arm2_Ioc_eq_sum_card_eq_Icc. -/
theorem card_le_arm2_Ioc_eq_sum_card_eq_Icc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card = ∑ s ∈ Finset.Icc 0 t, ((Finset.filter (fun L => Arm2CertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_le_eq_sum_card_eq_Icc_filter_Ioc

/-- card_threshold_either_Ioc_eq_sum_card_eq_Icc. -/
theorem card_threshold_either_Ioc_eq_sum_card_eq_Icc {r J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = ∑ s ∈ Finset.Icc t M, ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_threshold_eq_sum_card_eq_Icc_filter_Ioc hM

/-- card_eq_either_Ioc_eq_card_threshold_sub_succ. -/
theorem card_eq_either_Ioc_eq_card_threshold_sub_succ {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card - ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card :=
  card_eq_eq_card_threshold_sub_succ_filter_Ioc

/-- card_lt_either_Ioc_eq_sum_card_eq_Ico. -/
theorem card_lt_either_Ioc_eq_sum_card_eq_Ico {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card = ∑ s ∈ Finset.Ico 0 t, ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_lt_eq_sum_card_eq_Ico_filter_Ioc

/-- card_le_either_Ioc_eq_sum_card_eq_Icc. -/
theorem card_le_either_Ioc_eq_sum_card_eq_Icc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card = ∑ s ∈ Finset.Icc 0 t, ((Finset.filter (fun L => EitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_le_eq_sum_card_eq_Icc_filter_Ioc

/-- card_threshold_both_Ioc_eq_sum_card_eq_Icc. -/
theorem card_threshold_both_Ioc_eq_sum_card_eq_Icc {r J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = ∑ s ∈ Finset.Icc t M, ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_threshold_eq_sum_card_eq_Icc_filter_Ioc hM

/-- card_eq_both_Ioc_eq_card_threshold_sub_succ. -/
theorem card_eq_both_Ioc_eq_card_threshold_sub_succ {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card - ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card :=
  card_eq_eq_card_threshold_sub_succ_filter_Ioc

/-- card_lt_both_Ioc_eq_sum_card_eq_Ico. -/
theorem card_lt_both_Ioc_eq_sum_card_eq_Ico {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card = ∑ s ∈ Finset.Ico 0 t, ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_lt_eq_sum_card_eq_Ico_filter_Ioc

/-- card_le_both_Ioc_eq_sum_card_eq_Icc. -/
theorem card_le_both_Ioc_eq_sum_card_eq_Icc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card = ∑ s ∈ Finset.Icc 0 t, ((Finset.filter (fun L => BothCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_le_eq_sum_card_eq_Icc_filter_Ioc

/-- card_threshold_neither_Ioc_eq_sum_card_eq_Icc. -/
theorem card_threshold_neither_Ioc_eq_sum_card_eq_Icc {r J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = ∑ s ∈ Finset.Icc t M, ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_threshold_eq_sum_card_eq_Icc_filter_Ioc hM

/-- card_eq_neither_Ioc_eq_card_threshold_sub_succ. -/
theorem card_eq_neither_Ioc_eq_card_threshold_sub_succ {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card - ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card :=
  card_eq_eq_card_threshold_sub_succ_filter_Ioc

/-- card_lt_neither_Ioc_eq_sum_card_eq_Ico. -/
theorem card_lt_neither_Ioc_eq_sum_card_eq_Ico {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card = ∑ s ∈ Finset.Ico 0 t, ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_lt_eq_sum_card_eq_Ico_filter_Ioc

/-- card_le_neither_Ioc_eq_sum_card_eq_Icc. -/
theorem card_le_neither_Ioc_eq_sum_card_eq_Icc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card = ∑ s ∈ Finset.Icc 0 t, ((Finset.filter (fun L => NeitherCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_le_eq_sum_card_eq_Icc_filter_Ioc

/-- card_threshold_exactlyOne_Ioc_eq_sum_card_eq_Icc. -/
theorem card_threshold_exactlyOne_Ioc_eq_sum_card_eq_Icc {r J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = ∑ s ∈ Finset.Icc t M, ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_threshold_eq_sum_card_eq_Icc_filter_Ioc hM

/-- card_eq_exactlyOne_Ioc_eq_card_threshold_sub_succ. -/
theorem card_eq_exactlyOne_Ioc_eq_card_threshold_sub_succ {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card - ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card :=
  card_eq_eq_card_threshold_sub_succ_filter_Ioc

/-- card_lt_exactlyOne_Ioc_eq_sum_card_eq_Ico. -/
theorem card_lt_exactlyOne_Ioc_eq_sum_card_eq_Ico {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card = ∑ s ∈ Finset.Ico 0 t, ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_lt_eq_sum_card_eq_Ico_filter_Ioc

/-- card_le_exactlyOne_Ioc_eq_sum_card_eq_Icc. -/
theorem card_le_exactlyOne_Ioc_eq_sum_card_eq_Icc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card = ∑ s ∈ Finset.Icc 0 t, ((Finset.filter (fun L => ExactlyOneCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_le_eq_sum_card_eq_Icc_filter_Ioc

/-- card_threshold_arm1Only_Ioc_eq_sum_card_eq_Icc. -/
theorem card_threshold_arm1Only_Ioc_eq_sum_card_eq_Icc {r J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = ∑ s ∈ Finset.Icc t M, ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_threshold_eq_sum_card_eq_Icc_filter_Ioc hM

/-- card_eq_arm1Only_Ioc_eq_card_threshold_sub_succ. -/
theorem card_eq_arm1Only_Ioc_eq_card_threshold_sub_succ {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card - ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card :=
  card_eq_eq_card_threshold_sub_succ_filter_Ioc

/-- card_lt_arm1Only_Ioc_eq_sum_card_eq_Ico. -/
theorem card_lt_arm1Only_Ioc_eq_sum_card_eq_Ico {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card = ∑ s ∈ Finset.Ico 0 t, ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_lt_eq_sum_card_eq_Ico_filter_Ioc

/-- card_le_arm1Only_Ioc_eq_sum_card_eq_Icc. -/
theorem card_le_arm1Only_Ioc_eq_sum_card_eq_Icc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card = ∑ s ∈ Finset.Icc 0 t, ((Finset.filter (fun L => Arm1OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_le_eq_sum_card_eq_Icc_filter_Ioc

/-- card_threshold_arm2Only_Ioc_eq_sum_card_eq_Icc. -/
theorem card_threshold_arm2Only_Ioc_eq_sum_card_eq_Icc {r J K M t : ℕ} {f : ℕ → ℕ}
    (hM : ∀ L ∈ (Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)), f L ≤ M) :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card = ∑ s ∈ Finset.Icc t M, ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_threshold_eq_sum_card_eq_Icc_filter_Ioc hM

/-- card_eq_arm2Only_Ioc_eq_card_threshold_sub_succ. -/
theorem card_eq_arm2Only_Ioc_eq_card_threshold_sub_succ {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = t)).card = ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t ≤ f L)).card - ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => t + 1 ≤ f L)).card :=
  card_eq_eq_card_threshold_sub_succ_filter_Ioc

/-- card_lt_arm2Only_Ioc_eq_sum_card_eq_Ico. -/
theorem card_lt_arm2Only_Ioc_eq_sum_card_eq_Ico {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L < t)).card = ∑ s ∈ Finset.Ico 0 t, ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_lt_eq_sum_card_eq_Ico_filter_Ioc

/-- card_le_arm2Only_Ioc_eq_sum_card_eq_Icc. -/
theorem card_le_arm2Only_Ioc_eq_sum_card_eq_Icc {r J K t : ℕ} {f : ℕ → ℕ} :
    ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L ≤ t)).card = ∑ s ∈ Finset.Icc 0 t, ((Finset.filter (fun L => Arm2OnlyCertThrough r L) (Finset.Ioc J K)).filter (fun L => f L = s)).card :=
  card_le_eq_sum_card_eq_Icc_filter_Ioc

#print axioms sum_card_eq_eq_card
#print axioms card_threshold_eq_sum_card_eq_Icc_filter_Ioc
#print axioms card_eq_eq_card_threshold_sub_succ_filter_Ioc
#print axioms card_lt_eq_sum_card_eq_Ico_filter_Ioc
#print axioms card_le_eq_sum_card_eq_Icc_filter_Ioc
#print axioms card_threshold_both_Ioc_eq_sum_card_eq_Icc

end B17SlopeTests
