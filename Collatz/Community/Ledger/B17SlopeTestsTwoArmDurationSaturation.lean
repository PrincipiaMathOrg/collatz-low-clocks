import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmDurationSplit

/-!
# B17 slope tests: emptiness and fullness of arm-phase windows

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice counted each arm phase in
a horizon window `J < L ≤ K`, split the counts, and gave
positivity criteria.  Here each phase count is zero exactly
under an explicit earliest-clock criterion, and equals the full
window length `K - J` exactly under the dual saturation
criterion; the empty window `J = K` is included in every
criterion.  The neither/either counts are complementary in
every window.  This is not another fixed moment: the
uniform-power slice closed that family.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- The arm1CertThrough window count is zero exactly under its
earliest-clock criterion. -/
theorem card_arm1CertThrough_Ioc_eq_zero_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card = 0 ↔ J = K ∨ K < A := by
  rw [card_arm1CertThrough_Ioc hA hB hJK]
  omega

/-- The arm1CertThrough window count fills the whole window exactly under its
earliest-clock criterion. -/
theorem card_arm1CertThrough_Ioc_eq_sub_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card = K - J ↔ J = K ∨ A ≤ J + 1 := by
  rw [card_arm1CertThrough_Ioc hA hB hJK]
  omega

/-- The arm2CertThrough window count is zero exactly under its
earliest-clock criterion. -/
theorem card_arm2CertThrough_Ioc_eq_zero_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card = 0 ↔ J = K ∨ K < B := by
  rw [card_arm2CertThrough_Ioc hA hB hJK]
  omega

/-- The arm2CertThrough window count fills the whole window exactly under its
earliest-clock criterion. -/
theorem card_arm2CertThrough_Ioc_eq_sub_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card = K - J ↔ J = K ∨ B ≤ J + 1 := by
  rw [card_arm2CertThrough_Ioc hA hB hJK]
  omega

/-- The eitherCertThrough window count is zero exactly under its
earliest-clock criterion. -/
theorem card_eitherCertThrough_Ioc_eq_zero_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card = 0 ↔ J = K ∨ K < min A B := by
  rw [card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- The eitherCertThrough window count fills the whole window exactly under its
earliest-clock criterion. -/
theorem card_eitherCertThrough_Ioc_eq_sub_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card = K - J ↔ J = K ∨ min A B ≤ J + 1 := by
  rw [card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- The bothCertThrough window count is zero exactly under its
earliest-clock criterion. -/
theorem card_bothCertThrough_Ioc_eq_zero_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card = 0 ↔ J = K ∨ K < max A B := by
  rw [card_bothCertThrough_Ioc hA hB hJK]
  omega

/-- The bothCertThrough window count fills the whole window exactly under its
earliest-clock criterion. -/
theorem card_bothCertThrough_Ioc_eq_sub_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card = K - J ↔ J = K ∨ max A B ≤ J + 1 := by
  rw [card_bothCertThrough_Ioc hA hB hJK]
  omega

/-- The neitherCertThrough window count is zero exactly under its
earliest-clock criterion. -/
theorem card_neitherCertThrough_Ioc_eq_zero_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card = 0 ↔ J = K ∨ min A B ≤ J + 1 := by
  rw [card_neitherCertThrough_Ioc hA hB hJK]
  omega

/-- The neitherCertThrough window count fills the whole window exactly under its
earliest-clock criterion. -/
theorem card_neitherCertThrough_Ioc_eq_sub_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card = K - J ↔ J = K ∨ K < min A B := by
  rw [card_neitherCertThrough_Ioc hA hB hJK]
  omega

/-- The exactlyOneCertThrough window count is zero exactly under its
earliest-clock criterion. -/
theorem card_exactlyOneCertThrough_Ioc_eq_zero_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card = 0 ↔ J = K ∨ max A B ≤ J + 1 ∨ K < min A B ∨ A = B := by
  rw [card_exactlyOneCertThrough_Ioc hA hB hJK]
  omega

/-- The exactlyOneCertThrough window count fills the whole window exactly under its
earliest-clock criterion. -/
theorem card_exactlyOneCertThrough_Ioc_eq_sub_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card = K - J ↔ J = K ∨ (min A B ≤ J + 1 ∧ K < max A B) := by
  rw [card_exactlyOneCertThrough_Ioc hA hB hJK]
  omega

/-- The arm1OnlyCertThrough window count is zero exactly under its
earliest-clock criterion. -/
theorem card_arm1OnlyCertThrough_Ioc_eq_zero_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card = 0 ↔ J = K ∨ B ≤ J + 1 ∨ B ≤ A ∨ K < A := by
  rw [card_arm1OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- The arm1OnlyCertThrough window count fills the whole window exactly under its
earliest-clock criterion. -/
theorem card_arm1OnlyCertThrough_Ioc_eq_sub_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card = K - J ↔ J = K ∨ (A ≤ J + 1 ∧ K < B) := by
  rw [card_arm1OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- The arm2OnlyCertThrough window count is zero exactly under its
earliest-clock criterion. -/
theorem card_arm2OnlyCertThrough_Ioc_eq_zero_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card = 0 ↔ J = K ∨ A ≤ J + 1 ∨ A ≤ B ∨ K < B := by
  rw [card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- The arm2OnlyCertThrough window count fills the whole window exactly under its
earliest-clock criterion. -/
theorem card_arm2OnlyCertThrough_Ioc_eq_sub_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card = K - J ↔ J = K ∨ (B ≤ J + 1 ∧ K < A) := by
  rw [card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- The neither and either window counts are complementary. -/
theorem card_neither_add_either_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card +
        (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card = K - J := by
  rw [card_neitherCertThrough_Ioc hA hB hJK,
    card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- Source parameterization: from a both clock at `K`, there are
earliest arm clocks `A B ≤ K` such that the both window count
fills the window exactly under its saturation criterion, the
exactly-one window count is zero exactly under its emptiness
criterion, and the neither/either window counts are
complementary. -/
theorem exists_arm_duration_window_saturation_param
    {low t J K : ℕ} (hJK : J ≤ K)
    (h : BothCertThrough (230 + 256 * low + 65536 * t) K) :
    ∃ A B, A ≤ K ∧ B ≤ K ∧
      ((Finset.filter
          (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card = K - J ↔
        J = K ∨ max A B ≤ J + 1) ∧
      ((Finset.filter
          (fun L => ExactlyOneCertThrough
            (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card = 0 ↔
        J = K ∨ max A B ≤ J + 1 ∨ K < min A B ∨ A = B) ∧
      (Finset.filter
          (fun L => NeitherCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card +
        (Finset.filter
          (fun L => EitherCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card = K - J := by
  obtain ⟨A, ⟨hAK, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBK, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  exact ⟨A, B, hAK, hBK,
    card_bothCertThrough_Ioc_eq_sub_iff
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK,
    card_exactlyOneCertThrough_Ioc_eq_zero_iff
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK,
    card_neither_add_either_Ioc
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK⟩

end B17SlopeTests
#print axioms B17SlopeTests.card_arm1CertThrough_Ioc_eq_zero_iff
#print axioms B17SlopeTests.card_arm1CertThrough_Ioc_eq_sub_iff
#print axioms B17SlopeTests.card_arm2CertThrough_Ioc_eq_zero_iff
#print axioms B17SlopeTests.card_arm2CertThrough_Ioc_eq_sub_iff
#print axioms B17SlopeTests.card_eitherCertThrough_Ioc_eq_zero_iff
#print axioms B17SlopeTests.card_eitherCertThrough_Ioc_eq_sub_iff
#print axioms B17SlopeTests.card_bothCertThrough_Ioc_eq_zero_iff
#print axioms B17SlopeTests.card_bothCertThrough_Ioc_eq_sub_iff
#print axioms B17SlopeTests.card_neitherCertThrough_Ioc_eq_zero_iff
#print axioms B17SlopeTests.card_neitherCertThrough_Ioc_eq_sub_iff
#print axioms B17SlopeTests.card_exactlyOneCertThrough_Ioc_eq_zero_iff
#print axioms B17SlopeTests.card_exactlyOneCertThrough_Ioc_eq_sub_iff
#print axioms B17SlopeTests.card_arm1OnlyCertThrough_Ioc_eq_zero_iff
#print axioms B17SlopeTests.card_arm1OnlyCertThrough_Ioc_eq_sub_iff
#print axioms B17SlopeTests.card_arm2OnlyCertThrough_Ioc_eq_zero_iff
#print axioms B17SlopeTests.card_arm2OnlyCertThrough_Ioc_eq_sub_iff
#print axioms B17SlopeTests.card_neither_add_either_Ioc
#print axioms B17SlopeTests.exists_arm_duration_window_saturation_param
