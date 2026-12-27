import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmDurationSaturation

/-!
# B17 slope tests: comparisons of arm-phase window counts

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slices counted each arm phase in
a horizon window `J < L ≤ K` and gave emptiness/fullness
criteria.  Here the phase counts are compared with each other:
the subset order between phases, exact equality criteria for
the comparable pairs, and the strict arm1-versus-arm2 order,
which detects which earliest arm clock arrives first inside
the window span.  This is not another fixed moment: the
uniform-power slice closed that family.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- The both window count does not exceed the either window count. -/
theorem card_bothCertThrough_le_card_eitherCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_bothCertThrough_Ioc hA hB hJK,
    card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- The both window count does not exceed the arm1 window count. -/
theorem card_bothCertThrough_le_card_arm1CertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_bothCertThrough_Ioc hA hB hJK,
    card_arm1CertThrough_Ioc hA hB hJK]
  omega

/-- The both window count does not exceed the arm2 window count. -/
theorem card_bothCertThrough_le_card_arm2CertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_bothCertThrough_Ioc hA hB hJK,
    card_arm2CertThrough_Ioc hA hB hJK]
  omega

/-- The arm1 window count does not exceed the either window count. -/
theorem card_arm1CertThrough_le_card_eitherCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm1CertThrough_Ioc hA hB hJK,
    card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- The arm2 window count does not exceed the either window count. -/
theorem card_arm2CertThrough_le_card_eitherCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm2CertThrough_Ioc hA hB hJK,
    card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- The arm1Only window count does not exceed the exactlyOne window count. -/
theorem card_arm1OnlyCertThrough_le_card_exactlyOneCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm1OnlyCertThrough_Ioc hA hB hJK,
    card_exactlyOneCertThrough_Ioc hA hB hJK]
  omega

/-- The arm2Only window count does not exceed the exactlyOne window count. -/
theorem card_arm2OnlyCertThrough_le_card_exactlyOneCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm2OnlyCertThrough_Ioc hA hB hJK,
    card_exactlyOneCertThrough_Ioc hA hB hJK]
  omega

/-- The exactlyOne window count does not exceed the either window count. -/
theorem card_exactlyOneCertThrough_le_card_eitherCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card ≤
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_exactlyOneCertThrough_Ioc hA hB hJK,
    card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- The both and either window counts agree exactly under the earliest-clock criterion. -/
theorem card_bothCertThrough_eq_card_eitherCertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card ↔ J = K ∨ max A B ≤ J + 1 ∨ K < min A B ∨ A = B := by
  rw [card_bothCertThrough_Ioc hA hB hJK,
    card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- The arm1 and either window counts agree exactly under the earliest-clock criterion. -/
theorem card_arm1CertThrough_eq_card_eitherCertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card ↔ J = K ∨ A ≤ J + 1 ∨ A ≤ B ∨ K < B := by
  rw [card_arm1CertThrough_Ioc hA hB hJK,
    card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- The arm2 and either window counts agree exactly under the earliest-clock criterion. -/
theorem card_arm2CertThrough_eq_card_eitherCertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card ↔ J = K ∨ B ≤ J + 1 ∨ B ≤ A ∨ K < A := by
  rw [card_arm2CertThrough_Ioc hA hB hJK,
    card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- The arm1 and both window counts agree exactly under the earliest-clock criterion. -/
theorem card_arm1CertThrough_eq_card_bothCertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card ↔ J = K ∨ B ≤ J + 1 ∨ B ≤ A ∨ K < A := by
  rw [card_arm1CertThrough_Ioc hA hB hJK,
    card_bothCertThrough_Ioc hA hB hJK]
  omega

/-- The arm2 and both window counts agree exactly under the earliest-clock criterion. -/
theorem card_arm2CertThrough_eq_card_bothCertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card ↔ J = K ∨ A ≤ J + 1 ∨ A ≤ B ∨ K < B := by
  rw [card_arm2CertThrough_Ioc hA hB hJK,
    card_bothCertThrough_Ioc hA hB hJK]
  omega

/-- The exactlyOne and arm1Only window counts agree exactly under the earliest-clock criterion. -/
theorem card_exactlyOneCertThrough_eq_card_arm1OnlyCertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card ↔ J = K ∨ A ≤ J + 1 ∨ A ≤ B ∨ K < B := by
  rw [card_exactlyOneCertThrough_Ioc hA hB hJK,
    card_arm1OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- The exactlyOne and arm2Only window counts agree exactly under the earliest-clock criterion. -/
theorem card_exactlyOneCertThrough_eq_card_arm2OnlyCertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card ↔ J = K ∨ B ≤ J + 1 ∨ B ≤ A ∨ K < A := by
  rw [card_exactlyOneCertThrough_Ioc hA hB hJK,
    card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- Arm 1 certifies at strictly fewer window clocks than arm 2 exactly when arm 2 arrives first inside the window span. -/
theorem card_arm1CertThrough_lt_card_arm2CertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card <
      (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card ↔ J < K ∧ B < A ∧ J + 1 < A ∧ B ≤ K := by
  rw [card_arm1CertThrough_Ioc hA hB hJK,
    card_arm2CertThrough_Ioc hA hB hJK]
  omega

/-- Arm 2 certifies at strictly fewer window clocks than arm 1 exactly when arm 1 arrives first inside the window span. -/
theorem card_arm2CertThrough_lt_card_arm1CertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card <
      (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card ↔ J < K ∧ A < B ∧ J + 1 < B ∧ A ≤ K := by
  rw [card_arm2CertThrough_Ioc hA hB hJK,
    card_arm1CertThrough_Ioc hA hB hJK]
  omega

/-- The arm1 and arm2 window counts agree exactly under the earliest-clock criterion. -/
theorem card_arm1CertThrough_eq_card_arm2CertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card ↔ J = K ∨ A = B ∨ K < min A B ∨ max A B ≤ J + 1 := by
  rw [card_arm1CertThrough_Ioc hA hB hJK,
    card_arm2CertThrough_Ioc hA hB hJK]
  omega

/-- The arm1Only and arm2Only window counts agree exactly under the earliest-clock criterion. -/
theorem card_arm1OnlyCertThrough_eq_card_arm2OnlyCertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card ↔ ¬ (max (J + 1) A < min (K + 1) B) ∧
        ¬ (max (J + 1) B < min (K + 1) A) := by
  rw [card_arm1OnlyCertThrough_Ioc hA hB hJK,
    card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- The both window count is strictly below the either window count exactly when an exactly-one clock lies in the window. -/
theorem card_bothCertThrough_lt_card_eitherCertThrough_Ioc_iff
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card <
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card ↔ max (J + 1) (min A B) < min (K + 1) (max A B) := by
  rw [card_bothCertThrough_Ioc hA hB hJK,
    card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- Source parameterization: from a both clock at `K`, there are
earliest arm clocks `A B ≤ K` such that the both window count
does not exceed the either window count, the arm1 and arm2
window counts agree exactly under their criterion, and arm 1
certifies at strictly fewer window clocks than arm 2 exactly
under its criterion. -/
theorem exists_arm_duration_window_comparison_param
    {low t J K : ℕ} (hJK : J ≤ K)
    (h : BothCertThrough (230 + 256 * low + 65536 * t) K) :
    ∃ A B, A ≤ K ∧ B ≤ K ∧
      (Finset.filter
          (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card ≤
        (Finset.filter
          (fun L => EitherCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card ∧
      ((Finset.filter
          (fun L => Arm1CertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card =
        (Finset.filter
          (fun L => Arm2CertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card ↔
        J = K ∨ A = B ∨ K < min A B ∨ max A B ≤ J + 1) ∧
      ((Finset.filter
          (fun L => Arm1CertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card <
        (Finset.filter
          (fun L => Arm2CertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card ↔
        J < K ∧ B < A ∧ J + 1 < A ∧ B ≤ K) := by
  obtain ⟨A, ⟨hAK, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBK, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  exact ⟨A, B, hAK, hBK,
    card_bothCertThrough_le_card_eitherCertThrough_Ioc
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK,
    card_arm1CertThrough_eq_card_arm2CertThrough_Ioc_iff
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK,
    card_arm1CertThrough_lt_card_arm2CertThrough_Ioc_iff
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK⟩

end B17SlopeTests
#print axioms B17SlopeTests.card_bothCertThrough_le_card_eitherCertThrough_Ioc
#print axioms B17SlopeTests.card_bothCertThrough_le_card_arm1CertThrough_Ioc
#print axioms B17SlopeTests.card_bothCertThrough_le_card_arm2CertThrough_Ioc
#print axioms B17SlopeTests.card_arm1CertThrough_le_card_eitherCertThrough_Ioc
#print axioms B17SlopeTests.card_arm2CertThrough_le_card_eitherCertThrough_Ioc
#print axioms B17SlopeTests.card_arm1OnlyCertThrough_le_card_exactlyOneCertThrough_Ioc
#print axioms B17SlopeTests.card_arm2OnlyCertThrough_le_card_exactlyOneCertThrough_Ioc
#print axioms B17SlopeTests.card_exactlyOneCertThrough_le_card_eitherCertThrough_Ioc
#print axioms B17SlopeTests.card_bothCertThrough_eq_card_eitherCertThrough_Ioc_iff
#print axioms B17SlopeTests.card_arm1CertThrough_eq_card_eitherCertThrough_Ioc_iff
#print axioms B17SlopeTests.card_arm2CertThrough_eq_card_eitherCertThrough_Ioc_iff
#print axioms B17SlopeTests.card_arm1CertThrough_eq_card_bothCertThrough_Ioc_iff
#print axioms B17SlopeTests.card_arm2CertThrough_eq_card_bothCertThrough_Ioc_iff
#print axioms B17SlopeTests.card_exactlyOneCertThrough_eq_card_arm1OnlyCertThrough_Ioc_iff
#print axioms B17SlopeTests.card_exactlyOneCertThrough_eq_card_arm2OnlyCertThrough_Ioc_iff
#print axioms B17SlopeTests.card_arm1CertThrough_lt_card_arm2CertThrough_Ioc_iff
#print axioms B17SlopeTests.card_arm2CertThrough_lt_card_arm1CertThrough_Ioc_iff
#print axioms B17SlopeTests.card_arm1CertThrough_eq_card_arm2CertThrough_Ioc_iff
#print axioms B17SlopeTests.card_arm1OnlyCertThrough_eq_card_arm2OnlyCertThrough_Ioc_iff
#print axioms B17SlopeTests.card_bothCertThrough_lt_card_eitherCertThrough_Ioc_iff
#print axioms B17SlopeTests.exists_arm_duration_window_comparison_param
