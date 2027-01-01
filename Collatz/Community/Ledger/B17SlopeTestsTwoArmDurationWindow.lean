import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmDurationRecovery

/-!
# B17 slope tests: arm-phase durations in a horizon window

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slices counted arm phases on
`L ≤ J` and recovered the earliest clocks from those durations.
Here we count each phase in a horizon window `J < L ≤ K`: every
count is a truncated interval length in the earliest arm clocks
`A`, `B` and the window endpoints.  After both clocks have
arrived (`max A B ≤ J`) the window is entirely both-certifying;
before either arrives (`K < min A B`) it is entirely neither.
Inclusion-exclusion and the phase partition hold in every
window.  This is not another fixed moment: the uniform-power
slice closed that family.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- A window count is the difference of the two horizon counts. -/
private theorem card_filter_Ioc_eq_sub
    {P : ℕ → Prop} [DecidablePred P] {J K : ℕ} (hJK : J ≤ K) :
    (Finset.filter P (Finset.Ioc J K)).card =
      (Finset.filter P (Finset.range (K + 1))).card -
        (Finset.filter P (Finset.range (J + 1))).card := by
  have hunion : Finset.range (K + 1) =
      Finset.range (J + 1) ∪ Finset.Ioc J K := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.filter P (Finset.range (J + 1)))
      (Finset.filter P (Finset.Ioc J K)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc] at hx1 hx2
    omega
  have hcard := congrArg
    (fun s => (Finset.filter P s).card) hunion
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint hdisj] at hcard
  omega

/-- Number of window clocks `J < L ≤ K` through which
arm 1 certifies. -/
theorem card_arm1CertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card =
      K + 1 - max (J + 1) A := by
  rw [card_filter_Ioc_eq_sub hJK, card_arm1CertThrough_le hA hB,
    card_arm1CertThrough_le hA hB]
  omega

/-- Number of window clocks `J < L ≤ K` through which
arm 2 certifies. -/
theorem card_arm2CertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card =
      K + 1 - max (J + 1) B := by
  rw [card_filter_Ioc_eq_sub hJK, card_arm2CertThrough_le hA hB,
    card_arm2CertThrough_le hA hB]
  omega

/-- Number of window clocks `J < L ≤ K` through which
either arm certifies. -/
theorem card_eitherCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card =
      K + 1 - max (J + 1) (min A B) := by
  rw [card_filter_Ioc_eq_sub hJK, card_eitherCertThrough_le hA hB,
    card_eitherCertThrough_le hA hB]
  omega

/-- Number of window clocks `J < L ≤ K` through which
both arms certifies. -/
theorem card_bothCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card =
      K + 1 - max (J + 1) (max A B) := by
  rw [card_filter_Ioc_eq_sub hJK, card_bothCertThrough_le hA hB,
    card_bothCertThrough_le hA hB]
  omega

/-- Number of window clocks `J < L ≤ K` through which
neither arm certifies. -/
theorem card_neitherCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card =
      min (K + 1) (min A B) - (J + 1) := by
  rw [card_filter_Ioc_eq_sub hJK, card_neitherCertThrough_le hA hB,
    card_neitherCertThrough_le hA hB]
  omega

/-- Number of window clocks `J < L ≤ K` through which
exactly one arm certifies. -/
theorem card_exactlyOneCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card =
      min (K + 1) (max A B) - max (J + 1) (min A B) := by
  rw [card_filter_Ioc_eq_sub hJK, card_exactlyOneCertThrough_le hA hB,
    card_exactlyOneCertThrough_le hA hB]
  omega

/-- Number of window clocks `J < L ≤ K` through which
arm 1 only certifies. -/
theorem card_arm1OnlyCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card =
      min (K + 1) B - max (J + 1) A := by
  rw [card_filter_Ioc_eq_sub hJK, card_arm1OnlyCertThrough_le hA hB,
    card_arm1OnlyCertThrough_le hA hB]
  omega

/-- Number of window clocks `J < L ≤ K` through which
arm 2 only certifies. -/
theorem card_arm2OnlyCertThrough_Ioc
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card =
      min (K + 1) A - max (J + 1) B := by
  rw [card_filter_Ioc_eq_sub hJK, card_arm2OnlyCertThrough_le hA hB,
    card_arm2OnlyCertThrough_le hA hB]
  omega

/-- After both earliest clocks have arrived, every window clock is both-certifying. -/
theorem card_bothCertThrough_Ioc_of_max_le
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K)    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card = K - J := by
  rw [card_bothCertThrough_Ioc hA hB hJK]
  omega

/-- After both earliest clocks have arrived, no window clock is exactly-one. -/
theorem card_exactlyOneCertThrough_Ioc_of_max_le
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K)    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card = 0 := by
  rw [card_exactlyOneCertThrough_Ioc hA hB hJK]
  omega

/-- After both earliest clocks have arrived, no window clock is neither. -/
theorem card_neitherCertThrough_Ioc_of_max_le
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K)    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card = 0 := by
  rw [card_neitherCertThrough_Ioc hA hB hJK]
  omega

/-- After both earliest clocks have arrived, no window clock is arm1-only. -/
theorem card_arm1OnlyCertThrough_Ioc_of_max_le
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K)    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card = 0 := by
  rw [card_arm1OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- After both earliest clocks have arrived, no window clock is arm2-only. -/
theorem card_arm2OnlyCertThrough_Ioc_of_max_le
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K)    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card = 0 := by
  rw [card_arm2OnlyCertThrough_Ioc hA hB hJK]
  omega

/-- After both earliest clocks have arrived, every window clock is arm-1 certifying. -/
theorem card_arm1CertThrough_Ioc_of_max_le
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K)    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card = K - J := by
  rw [card_arm1CertThrough_Ioc hA hB hJK]
  omega

/-- Before either earliest clock arrives, every window clock is neither. -/
theorem card_neitherCertThrough_Ioc_of_lt_min
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K)    (hK : K < min A B) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card = K - J := by
  rw [card_neitherCertThrough_Ioc hA hB hJK]
  omega

/-- Before either earliest clock arrives, no window clock is either-certifying. -/
theorem card_eitherCertThrough_Ioc_of_lt_min
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K)    (hK : K < min A B) :
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card = 0 := by
  rw [card_eitherCertThrough_Ioc hA hB hJK]
  omega

/-- Inclusion-exclusion for arm durations in every window. -/
theorem card_arm_durations_Ioc_inclusion_exclusion
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.Ioc J K)).card +
        (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.Ioc J K)).card +
        (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm1CertThrough_Ioc hA hB hJK,
    card_arm2CertThrough_Ioc hA hB hJK,
    card_eitherCertThrough_Ioc hA hB hJK,
    card_bothCertThrough_Ioc hA hB hJK]
  omega

/-- The neither, exactly-one and both phases partition every window. -/
theorem card_phase_durations_Ioc_sum
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.Ioc J K)).card +
        (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card +
        (Finset.filter (fun L => BothCertThrough r L)
        (Finset.Ioc J K)).card = K - J := by
  rw [card_neitherCertThrough_Ioc hA hB hJK,
    card_exactlyOneCertThrough_Ioc hA hB hJK,
    card_bothCertThrough_Ioc hA hB hJK]
  omega

/-- The arm-only phases decompose the exactly-one phase in every window. -/
theorem card_armOnly_durations_Ioc_sum
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.Ioc J K)).card +
        (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.Ioc J K)).card =
      (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.Ioc J K)).card := by
  rw [card_arm1OnlyCertThrough_Ioc hA hB hJK,
    card_arm2OnlyCertThrough_Ioc hA hB hJK,
    card_exactlyOneCertThrough_Ioc hA hB hJK]
  omega

/-- Source parameterization: from a both clock at `K`, there are
earliest arm clocks `A B ≤ K` whose truncated interval lengths
give the both and exactly-one window counts, and the phases
partition the window. -/
theorem exists_arm_duration_window_param
    {low t J K : ℕ} (hJK : J ≤ K)
    (h : BothCertThrough (230 + 256 * low + 65536 * t) K) :
    ∃ A B, A ≤ K ∧ B ≤ K ∧
      (Finset.filter (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card =
        K + 1 - max (J + 1) (max A B) ∧
      (Finset.filter (fun L => ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card =
        min (K + 1) (max A B) - max (J + 1) (min A B) ∧
      (Finset.filter (fun L => NeitherCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card +
          (Finset.filter (fun L => ExactlyOneCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card +
          (Finset.filter (fun L => BothCertThrough (230 + 256 * low + 65536 * t) L)
            (Finset.Ioc J K)).card = K - J := by
  obtain ⟨A, ⟨hAK, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBK, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  refine ⟨A, B, hAK, hBK, ?_, ?_, ?_⟩
  · exact card_bothCertThrough_Ioc
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK
  · exact card_exactlyOneCertThrough_Ioc
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK
  · exact card_phase_durations_Ioc_sum
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hJK

end B17SlopeTests
#print axioms B17SlopeTests.card_arm1CertThrough_Ioc
#print axioms B17SlopeTests.card_arm2CertThrough_Ioc
#print axioms B17SlopeTests.card_eitherCertThrough_Ioc
#print axioms B17SlopeTests.card_bothCertThrough_Ioc
#print axioms B17SlopeTests.card_neitherCertThrough_Ioc
#print axioms B17SlopeTests.card_exactlyOneCertThrough_Ioc
#print axioms B17SlopeTests.card_arm1OnlyCertThrough_Ioc
#print axioms B17SlopeTests.card_arm2OnlyCertThrough_Ioc
#print axioms B17SlopeTests.card_bothCertThrough_Ioc_of_max_le
#print axioms B17SlopeTests.card_exactlyOneCertThrough_Ioc_of_max_le
#print axioms B17SlopeTests.card_neitherCertThrough_Ioc_of_max_le
#print axioms B17SlopeTests.card_arm1OnlyCertThrough_Ioc_of_max_le
#print axioms B17SlopeTests.card_arm2OnlyCertThrough_Ioc_of_max_le
#print axioms B17SlopeTests.card_arm1CertThrough_Ioc_of_max_le
#print axioms B17SlopeTests.card_neitherCertThrough_Ioc_of_lt_min
#print axioms B17SlopeTests.card_eitherCertThrough_Ioc_of_lt_min
#print axioms B17SlopeTests.card_arm_durations_Ioc_inclusion_exclusion
#print axioms B17SlopeTests.card_phase_durations_Ioc_sum
#print axioms B17SlopeTests.card_armOnly_durations_Ioc_sum
#print axioms B17SlopeTests.exists_arm_duration_window_param
