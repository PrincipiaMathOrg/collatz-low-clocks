import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmDurationComparison

/-!
# B17 slope tests: differences of arm-phase window counts

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  Previous slices counted each arm phase in a
horizon window `J < L ≤ K`, gave emptiness/fullness criteria,
and compared the counts.  Here are the exact difference and
max/min identities between those counts: e.g. the larger arm
count is the either count, the smaller is the both count, and
at most one only-phase occurs, so the smaller only-phase count
is zero.  This is not another fixed moment: the uniform-power
slice closed that family.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- Arm1 minus both window count is arm1-only. -/
theorem card_arm1CertThrough_sub_card_bothCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm1CertThrough_Ioc hA hB hJK, card_bothCertThrough_Ioc hA hB hJK, card_arm1OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Arm2 minus both window count is arm2-only. -/
theorem card_arm2CertThrough_sub_card_bothCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm2CertThrough_Ioc hA hB hJK, card_bothCertThrough_Ioc hA hB hJK, card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Either minus arm1 window count is arm2-only. -/
theorem card_eitherCertThrough_sub_card_arm1CertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_eitherCertThrough_Ioc hA hB hJK, card_arm1CertThrough_Ioc hA hB hJK, card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Either minus arm2 window count is arm1-only. -/
theorem card_eitherCertThrough_sub_card_arm2CertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_eitherCertThrough_Ioc hA hB hJK, card_arm2CertThrough_Ioc hA hB hJK, card_arm1OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Either minus both window count is exactly-one. -/
theorem card_eitherCertThrough_sub_card_bothCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_eitherCertThrough_Ioc hA hB hJK, card_bothCertThrough_Ioc hA hB hJK, card_exactlyOneCertThrough_Ioc hA hB hJK]
  omega

/-- Exactly-one minus arm1-only is arm2-only. -/
theorem card_exactlyOneCertThrough_sub_card_arm1OnlyCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_exactlyOneCertThrough_Ioc hA hB hJK, card_arm1OnlyCertThrough_Ioc hA hB hJK, card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Exactly-one minus arm2-only is arm1-only. -/
theorem card_exactlyOneCertThrough_sub_card_arm2OnlyCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_exactlyOneCertThrough_Ioc hA hB hJK, card_arm2OnlyCertThrough_Ioc hA hB hJK, card_arm1OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Arm count difference equals only-phase count difference. -/
theorem card_arm1CertThrough_sub_card_arm2CertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm1CertThrough_Ioc hA hB hJK, card_arm2CertThrough_Ioc hA hB hJK, card_arm1OnlyCertThrough_Ioc hA hB hJK, card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Mirror arm count difference identity. -/
theorem card_arm2CertThrough_sub_card_arm1CertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card - (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm2CertThrough_Ioc hA hB hJK, card_arm1CertThrough_Ioc hA hB hJK, card_arm2OnlyCertThrough_Ioc hA hB hJK, card_arm1OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Window length minus either is neither. -/
theorem sub_card_eitherCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    K - J - (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_eitherCertThrough_Ioc hA hB hJK, card_neitherCertThrough_Ioc hA hB hJK]
  omega

/-- Window length minus neither is either. -/
theorem sub_card_neitherCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    K - J - (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_neitherCertThrough_Ioc hA hB hJK, card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- Window length minus both is neither plus exactly-one. -/
theorem sub_card_bothCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    K - J - (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card + (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_bothCertThrough_Ioc hA hB hJK, card_neitherCertThrough_Ioc hA hB hJK, card_exactlyOneCertThrough_Ioc hA hB hJK]
  omega

/-- Window length minus exactly-one is neither plus both. -/
theorem sub_card_exactlyOneCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    K - J - (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card + (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_exactlyOneCertThrough_Ioc hA hB hJK, card_neitherCertThrough_Ioc hA hB hJK, card_bothCertThrough_Ioc hA hB hJK]
  omega

/-- Larger arm window count is either. -/
theorem max_card_armCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    max (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm1CertThrough_Ioc hA hB hJK, card_arm2CertThrough_Ioc hA hB hJK, card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- Smaller arm window count is both. -/
theorem min_card_armCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    min (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm1CertThrough_Ioc hA hB hJK, card_arm2CertThrough_Ioc hA hB hJK, card_bothCertThrough_Ioc hA hB hJK]
  omega

/-- Larger only-phase window count is exactly-one. -/
theorem max_card_armOnlyCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    max (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm1OnlyCertThrough_Ioc hA hB hJK, card_arm2OnlyCertThrough_Ioc hA hB hJK, card_exactlyOneCertThrough_Ioc hA hB hJK]
  omega

/-- Smaller only-phase window count is zero. -/
theorem min_card_armOnlyCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    min (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card = 0 := by
  rw [card_arm1OnlyCertThrough_Ioc hA hB hJK, card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Arm1 plus neither complements arm2-only in window. -/
theorem card_arm1CertThrough_add_card_neitherCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card + (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card =
      K - J - (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm1CertThrough_Ioc hA hB hJK, card_neitherCertThrough_Ioc hA hB hJK, card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Arm2 plus neither complements arm1-only in window. -/
theorem card_arm2CertThrough_add_card_neitherCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card + (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card =
      K - J - (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm2CertThrough_Ioc hA hB hJK, card_neitherCertThrough_Ioc hA hB hJK, card_arm1OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Concrete-parameter form: max/min arm window counts. -/
theorem exists_arm_duration_window_difference_param
    {low t J K : ℕ} (hJK : J ≤ K)
    (h : BothCertThrough (230 + 256 * low + 65536 * t) K) :
    ∃ A B, A ≤ K ∧ B ≤ K ∧
      max (Finset.filter
          (fun L => Arm1CertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card
        (Finset.filter
          (fun L => Arm2CertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card =
        (Finset.filter
          (fun L => EitherCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card ∧
      min (Finset.filter
          (fun L => Arm1OnlyCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card
        (Finset.filter
          (fun L => Arm2OnlyCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card = 0 := by
  obtain ⟨A, ⟨hAK, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBK, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  exact ⟨A, B, hAK, hBK,
    max_card_armCertThrough_Ioc ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK,
    min_card_armOnlyCertThrough_Ioc ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK⟩

end B17SlopeTests
#print axioms B17SlopeTests.card_arm1CertThrough_sub_card_bothCertThrough_Ioc
#print axioms B17SlopeTests.card_arm2CertThrough_sub_card_bothCertThrough_Ioc
#print axioms B17SlopeTests.card_eitherCertThrough_sub_card_arm1CertThrough_Ioc
#print axioms B17SlopeTests.card_eitherCertThrough_sub_card_arm2CertThrough_Ioc
#print axioms B17SlopeTests.card_eitherCertThrough_sub_card_bothCertThrough_Ioc
#print axioms B17SlopeTests.card_exactlyOneCertThrough_sub_card_arm1OnlyCertThrough_Ioc
#print axioms B17SlopeTests.card_exactlyOneCertThrough_sub_card_arm2OnlyCertThrough_Ioc
#print axioms B17SlopeTests.card_arm1CertThrough_sub_card_arm2CertThrough_Ioc
#print axioms B17SlopeTests.card_arm2CertThrough_sub_card_arm1CertThrough_Ioc
#print axioms B17SlopeTests.sub_card_eitherCertThrough_Ioc
#print axioms B17SlopeTests.sub_card_neitherCertThrough_Ioc
#print axioms B17SlopeTests.sub_card_bothCertThrough_Ioc
#print axioms B17SlopeTests.sub_card_exactlyOneCertThrough_Ioc
#print axioms B17SlopeTests.max_card_armCertThrough_Ioc
#print axioms B17SlopeTests.min_card_armCertThrough_Ioc
#print axioms B17SlopeTests.max_card_armOnlyCertThrough_Ioc
#print axioms B17SlopeTests.min_card_armOnlyCertThrough_Ioc
#print axioms B17SlopeTests.card_arm1CertThrough_add_card_neitherCertThrough_Ioc
#print axioms B17SlopeTests.card_arm2CertThrough_add_card_neitherCertThrough_Ioc
#print axioms B17SlopeTests.exists_arm_duration_window_difference_param
