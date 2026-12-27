import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmDurationWindow

/-!
# B17 slope tests: splitting and positivity of arm-phase windows

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice counted each arm phase in
a horizon window `J < L ≤ K`.  Here every phase count splits
additively at an intermediate clock, each phase occurs in the
window exactly under an explicit earliest-clock criterion, no
phase count exceeds the window length, and counts are monotone
in both window endpoints.  This is not another fixed moment:
the uniform-power slice closed that family.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- A filtered window count splits at any intermediate clock. -/
private theorem card_filter_Ioc_split
    {P : ℕ → Prop} [DecidablePred P] {J M K : ℕ}
    (hJM : J ≤ M) (hMK : M ≤ K) :
    (Finset.filter P (Finset.Ioc J K)).card =
      (Finset.filter P (Finset.Ioc J M)).card +
        (Finset.filter P (Finset.Ioc M K)).card := by
  have hunion : Finset.Ioc J K =
      Finset.Ioc J M ∪ Finset.Ioc M K := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.filter P (Finset.Ioc J M))
      (Finset.filter P (Finset.Ioc M K)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hx1 hx2
    omega
  have hcard := congrArg (fun s => (Finset.filter P s).card) hunion
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint hdisj] at hcard
  exact hcard

/-- A filtered window count is at most the window length. -/
private theorem card_filter_Ioc_le
    {P : ℕ → Prop} [DecidablePred P] {J K : ℕ} :
    (Finset.filter P (Finset.Ioc J K)).card ≤ K - J := by
  calc (Finset.filter P (Finset.Ioc J K)).card
      ≤ (Finset.Ioc J K).card :=
        Finset.card_le_card (Finset.filter_subset P _)
    _ = K - J := Nat.card_Ioc J K

/-- Widening a window on the right cannot decrease a filtered count. -/
private theorem card_filter_Ioc_mono_right
    {P : ℕ → Prop} [DecidablePred P] {J K K' : ℕ}
    (hKK : K ≤ K') :
    (Finset.filter P (Finset.Ioc J K)).card ≤
      (Finset.filter P (Finset.Ioc J K')).card := by
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro x hx
  simp only [Finset.mem_Ioc] at hx ⊢
  omega

/-- Widening a window on the left cannot decrease a filtered count. -/
private theorem card_filter_Ioc_mono_left
    {P : ℕ → Prop} [DecidablePred P] {J J' K : ℕ}
    (hJJ : J' ≤ J) :
    (Finset.filter P (Finset.Ioc J K)).card ≤
      (Finset.filter P (Finset.Ioc J' K)).card := by
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro x hx
  simp only [Finset.mem_Ioc] at hx ⊢
  omega

/-- The arm1 window count splits at an intermediate clock. -/
theorem card_arm1CertThrough_Ioc_split
    {r J M K : ℕ} (hJM : J ≤ M) (hMK : M ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J M)).card +
        (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc M K)).card :=
  card_filter_Ioc_split hJM hMK

/-- The arm2 window count splits at an intermediate clock. -/
theorem card_arm2CertThrough_Ioc_split
    {r J M K : ℕ} (hJM : J ≤ M) (hMK : M ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J M)).card +
        (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc M K)).card :=
  card_filter_Ioc_split hJM hMK

/-- The either window count splits at an intermediate clock. -/
theorem card_eitherCertThrough_Ioc_split
    {r J M K : ℕ} (hJM : J ≤ M) (hMK : M ≤ K) :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J M)).card +
        (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc M K)).card :=
  card_filter_Ioc_split hJM hMK

/-- The both window count splits at an intermediate clock. -/
theorem card_bothCertThrough_Ioc_split
    {r J M K : ℕ} (hJM : J ≤ M) (hMK : M ≤ K) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J M)).card +
        (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc M K)).card :=
  card_filter_Ioc_split hJM hMK

/-- The neither window count splits at an intermediate clock. -/
theorem card_neitherCertThrough_Ioc_split
    {r J M K : ℕ} (hJM : J ≤ M) (hMK : M ≤ K) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J M)).card +
        (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc M K)).card :=
  card_filter_Ioc_split hJM hMK

/-- The exactlyOne window count splits at an intermediate clock. -/
theorem card_exactlyOneCertThrough_Ioc_split
    {r J M K : ℕ} (hJM : J ≤ M) (hMK : M ≤ K) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J M)).card +
        (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc M K)).card :=
  card_filter_Ioc_split hJM hMK

/-- The arm1Only window count splits at an intermediate clock. -/
theorem card_arm1OnlyCertThrough_Ioc_split
    {r J M K : ℕ} (hJM : J ≤ M) (hMK : M ≤ K) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J M)).card +
        (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc M K)).card :=
  card_filter_Ioc_split hJM hMK

/-- The arm2Only window count splits at an intermediate clock. -/
theorem card_arm2OnlyCertThrough_Ioc_split
    {r J M K : ℕ} (hJM : J ≤ M) (hMK : M ≤ K) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J M)).card +
        (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc M K)).card :=
  card_filter_Ioc_split hJM hMK

/-- The arm1 phase occurs in the window exactly under its
earliest-clock criterion. -/
theorem card_arm1CertThrough_Ioc_pos_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    0 < (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card ↔ J < K ∧ A ≤ K := by
  rw [card_arm1CertThrough_Ioc hA hB hJK]
  omega

/-- The arm2 phase occurs in the window exactly under its
earliest-clock criterion. -/
theorem card_arm2CertThrough_Ioc_pos_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    0 < (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card ↔ J < K ∧ B ≤ K := by
  rw [card_arm2CertThrough_Ioc hA hB hJK]
  omega

/-- The either phase occurs in the window exactly under its
earliest-clock criterion. -/
theorem card_eitherCertThrough_Ioc_pos_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    0 < (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card ↔ J < K ∧ min A B ≤ K := by
  rw [card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- The both phase occurs in the window exactly under its
earliest-clock criterion. -/
theorem card_bothCertThrough_Ioc_pos_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    0 < (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card ↔ J < K ∧ max A B ≤ K := by
  rw [card_bothCertThrough_Ioc hA hB hJK]
  omega

/-- The neither phase occurs in the window exactly under its
earliest-clock criterion. -/
theorem card_neitherCertThrough_Ioc_pos_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    0 < (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card ↔ J < K ∧ J + 1 < min A B := by
  rw [card_neitherCertThrough_Ioc hA hB hJK]
  omega

/-- The exactlyOne phase occurs in the window exactly under its
earliest-clock criterion. -/
theorem card_exactlyOneCertThrough_Ioc_pos_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    0 < (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card ↔ max (J + 1) (min A B) < min (K + 1) (max A B) := by
  rw [card_exactlyOneCertThrough_Ioc hA hB hJK]
  omega

/-- The arm1Only phase occurs in the window exactly under its
earliest-clock criterion. -/
theorem card_arm1OnlyCertThrough_Ioc_pos_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    0 < (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card ↔ max (J + 1) A < min (K + 1) B := by
  rw [card_arm1OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- The arm2Only phase occurs in the window exactly under its
earliest-clock criterion. -/
theorem card_arm2OnlyCertThrough_Ioc_pos_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    0 < (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card ↔ max (J + 1) B < min (K + 1) A := by
  rw [card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- The arm1 window count is at most the window length. -/
theorem card_arm1CertThrough_Ioc_le
    {r J K : ℕ} :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card ≤ K - J :=
  card_filter_Ioc_le

/-- The arm2 window count is at most the window length. -/
theorem card_arm2CertThrough_Ioc_le
    {r J K : ℕ} :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card ≤ K - J :=
  card_filter_Ioc_le

/-- The either window count is at most the window length. -/
theorem card_eitherCertThrough_Ioc_le
    {r J K : ℕ} :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card ≤ K - J :=
  card_filter_Ioc_le

/-- The both window count is at most the window length. -/
theorem card_bothCertThrough_Ioc_le
    {r J K : ℕ} :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card ≤ K - J :=
  card_filter_Ioc_le

/-- The neither window count is at most the window length. -/
theorem card_neitherCertThrough_Ioc_le
    {r J K : ℕ} :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card ≤ K - J :=
  card_filter_Ioc_le

/-- The exactlyOne window count is at most the window length. -/
theorem card_exactlyOneCertThrough_Ioc_le
    {r J K : ℕ} :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card ≤ K - J :=
  card_filter_Ioc_le

/-- The arm1Only window count is at most the window length. -/
theorem card_arm1OnlyCertThrough_Ioc_le
    {r J K : ℕ} :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card ≤ K - J :=
  card_filter_Ioc_le

/-- The arm2Only window count is at most the window length. -/
theorem card_arm2OnlyCertThrough_Ioc_le
    {r J K : ℕ} :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card ≤ K - J :=
  card_filter_Ioc_le

/-- The either window count is monotone in the right endpoint. -/
theorem card_eitherCertThrough_Ioc_mono_right
    {r J K K' : ℕ} (hKK : K ≤ K') :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K')).card :=
  card_filter_Ioc_mono_right hKK

/-- The either window count is antitone in the left endpoint. -/
theorem card_eitherCertThrough_Ioc_mono_left
    {r J J' K : ℕ} (hJJ : J' ≤ J) :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J' K)).card :=
  card_filter_Ioc_mono_left hJJ

/-- The both window count is monotone in the right endpoint. -/
theorem card_bothCertThrough_Ioc_mono_right
    {r J K K' : ℕ} (hKK : K ≤ K') :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K')).card :=
  card_filter_Ioc_mono_right hKK

/-- The both window count is antitone in the left endpoint. -/
theorem card_bothCertThrough_Ioc_mono_left
    {r J J' K : ℕ} (hJJ : J' ≤ J) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J' K)).card :=
  card_filter_Ioc_mono_left hJJ

/-- The neither window count is monotone in the right endpoint. -/
theorem card_neitherCertThrough_Ioc_mono_right
    {r J K K' : ℕ} (hKK : K ≤ K') :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K')).card :=
  card_filter_Ioc_mono_right hKK

/-- The neither window count is antitone in the left endpoint. -/
theorem card_neitherCertThrough_Ioc_mono_left
    {r J J' K : ℕ} (hJJ : J' ≤ J) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J' K)).card :=
  card_filter_Ioc_mono_left hJJ

/-- The exactlyOne window count is monotone in the right endpoint. -/
theorem card_exactlyOneCertThrough_Ioc_mono_right
    {r J K K' : ℕ} (hKK : K ≤ K') :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K')).card :=
  card_filter_Ioc_mono_right hKK

/-- The exactlyOne window count is antitone in the left endpoint. -/
theorem card_exactlyOneCertThrough_Ioc_mono_left
    {r J J' K : ℕ} (hJJ : J' ≤ J) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J' K)).card :=
  card_filter_Ioc_mono_left hJJ

/-- Source parameterization: from a both clock at `K`, there are
earliest arm clocks `A B ≤ K` such that the both and exactly-one
window counts split at every intermediate clock, and the both
phase occurs in the window exactly when the window is nonempty
and both clocks have arrived by `K`. -/
theorem exists_arm_duration_window_split_param
    {low t J M K : ℕ} (hJM : J ≤ M) (hMK : M ≤ K)
    (h : BothCertThrough (230 + 256 * low + 65536 * t) K) :
    ∃ A B, A ≤ K ∧ B ≤ K ∧
      (Finset.filter
          (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card =
        (Finset.filter
          (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J M)).card +
          (Finset.filter
            (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc M K)).card ∧
      (Finset.filter
          (fun L => ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card =
        (Finset.filter
          (fun L => ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J M)).card +
          (Finset.filter
            (fun L => ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc M K)).card ∧
      (0 < (Finset.filter
          (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card ↔ J < K ∧ max A B ≤ K) := by
  obtain ⟨A, ⟨hAK, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBK, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  refine ⟨A, B, hAK, hBK, card_bothCertThrough_Ioc_split hJM hMK,
    card_exactlyOneCertThrough_Ioc_split hJM hMK, ?_⟩
  exact card_bothCertThrough_Ioc_pos_iff
    ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ (le_trans hJM hMK)

end B17SlopeTests
#print axioms B17SlopeTests.card_arm1CertThrough_Ioc_split
#print axioms B17SlopeTests.card_arm2CertThrough_Ioc_split
#print axioms B17SlopeTests.card_eitherCertThrough_Ioc_split
#print axioms B17SlopeTests.card_bothCertThrough_Ioc_split
#print axioms B17SlopeTests.card_neitherCertThrough_Ioc_split
#print axioms B17SlopeTests.card_exactlyOneCertThrough_Ioc_split
#print axioms B17SlopeTests.card_arm1OnlyCertThrough_Ioc_split
#print axioms B17SlopeTests.card_arm2OnlyCertThrough_Ioc_split
#print axioms B17SlopeTests.card_arm1CertThrough_Ioc_pos_iff
#print axioms B17SlopeTests.card_arm2CertThrough_Ioc_pos_iff
#print axioms B17SlopeTests.card_eitherCertThrough_Ioc_pos_iff
#print axioms B17SlopeTests.card_bothCertThrough_Ioc_pos_iff
#print axioms B17SlopeTests.card_neitherCertThrough_Ioc_pos_iff
#print axioms B17SlopeTests.card_exactlyOneCertThrough_Ioc_pos_iff
#print axioms B17SlopeTests.card_arm1OnlyCertThrough_Ioc_pos_iff
#print axioms B17SlopeTests.card_arm2OnlyCertThrough_Ioc_pos_iff
#print axioms B17SlopeTests.card_arm1CertThrough_Ioc_le
#print axioms B17SlopeTests.card_arm2CertThrough_Ioc_le
#print axioms B17SlopeTests.card_eitherCertThrough_Ioc_le
#print axioms B17SlopeTests.card_bothCertThrough_Ioc_le
#print axioms B17SlopeTests.card_neitherCertThrough_Ioc_le
#print axioms B17SlopeTests.card_exactlyOneCertThrough_Ioc_le
#print axioms B17SlopeTests.card_arm1OnlyCertThrough_Ioc_le
#print axioms B17SlopeTests.card_arm2OnlyCertThrough_Ioc_le
#print axioms B17SlopeTests.card_eitherCertThrough_Ioc_mono_right
#print axioms B17SlopeTests.card_eitherCertThrough_Ioc_mono_left
#print axioms B17SlopeTests.card_bothCertThrough_Ioc_mono_right
#print axioms B17SlopeTests.card_bothCertThrough_Ioc_mono_left
#print axioms B17SlopeTests.card_neitherCertThrough_Ioc_mono_right
#print axioms B17SlopeTests.card_neitherCertThrough_Ioc_mono_left
#print axioms B17SlopeTests.card_exactlyOneCertThrough_Ioc_mono_right
#print axioms B17SlopeTests.card_exactlyOneCertThrough_Ioc_mono_left
#print axioms B17SlopeTests.exists_arm_duration_window_split_param
