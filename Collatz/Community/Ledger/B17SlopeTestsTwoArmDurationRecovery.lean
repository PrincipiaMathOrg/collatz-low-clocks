import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmDurationCards

/-!
# B17 slope tests: recovering arm clocks from durations

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  The previous slice counted, for earliest
arm clocks `A` and `B`, how many clocks at or before a horizon
`J` lie in each arm phase.  This slice inverts those counts:
once the relevant earliest clock is inside the horizon, it is
recovered from the corresponding duration; the exactly-one
duration is the arm-clock spread; duration comparison recovers
the order of the two earliest clocks; and after both clocks
have arrived, the neither and exactly-one durations saturate
while the both duration grows by one per clock.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

/-- If arm 1's earliest clock is inside the horizon, it is
recovered from the arm-1 duration. -/
theorem earliest_arm1_clock_eq_of_le_card
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hAJ : A ≤ J) :
    A = J + 1 -
      (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.range (J + 1))).card := by
  rw [card_arm1CertThrough_le hA hB]
  omega

/-- If arm 2's earliest clock is inside the horizon, it is
recovered from the arm-2 duration. -/
theorem earliest_arm2_clock_eq_of_le_card
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hBJ : B ≤ J) :
    B = J + 1 -
      (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.range (J + 1))).card := by
  rw [card_arm2CertThrough_le hA hB]
  omega

/-- The earlier of the two earliest clocks is the neither
duration, once it is inside the horizon. -/
theorem min_arm_clocks_eq_card_neither_of_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : min A B ≤ J) :
    min A B =
      (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.range (J + 1))).card := by
  rw [card_neitherCertThrough_le hA hB]
  omega

/-- The later of the two earliest clocks is recovered from
the both duration, once it is inside the horizon. -/
theorem max_arm_clocks_eq_of_le_card_both
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : max A B ≤ J) :
    max A B = J + 1 -
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.range (J + 1))).card := by
  rw [card_bothCertThrough_le hA hB]
  omega

/-- Once both earliest clocks are inside the horizon, the
exactly-one duration is exactly the arm-clock spread. -/
theorem card_exactlyOne_eq_arm_clock_spread_of_max_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.range (J + 1))).card =
      (A - B) + (B - A) := by
  rw [card_exactlyOneCertThrough_le hA hB]
  omega

/-- Once both earliest clocks are inside the horizon, the
arm1-only duration is `B - A`. -/
theorem card_arm1Only_eq_sub_of_max_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.range (J + 1))).card = B - A := by
  rw [card_arm1OnlyCertThrough_le hA hB]
  omega

/-- Once both earliest clocks are inside the horizon, the
arm2-only duration is `A - B`. -/
theorem card_arm2Only_eq_sub_of_max_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.range (J + 1))).card = A - B := by
  rw [card_arm2OnlyCertThrough_le hA hB]
  omega

/-- Once both earliest clocks are inside the horizon, equal
arm durations iff the earliest clocks coincide. -/
theorem card_arm_durations_eq_iff_arm_clocks_eq_of_max_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.range (J + 1))).card =
      (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.range (J + 1))).card ↔ A = B := by
  rw [card_arm1CertThrough_le hA hB,
    card_arm2CertThrough_le hA hB]
  omega

/-- Once both earliest clocks are inside the horizon, arm 1
has the strictly larger duration iff its earliest clock is
strictly earlier. -/
theorem card_arm2_lt_card_arm1_iff_arm_clock_lt_of_max_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.range (J + 1))).card <
      (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.range (J + 1))).card ↔ A < B := by
  rw [card_arm1CertThrough_le hA hB,
    card_arm2CertThrough_le hA hB]
  omega

/-- Once both earliest clocks are inside the horizon, arm 2
has the strictly larger duration iff its earliest clock is
strictly earlier. -/
theorem card_arm1_lt_card_arm2_iff_arm_clock_lt_of_max_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.range (J + 1))).card <
      (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.range (J + 1))).card ↔ B < A := by
  rw [card_arm1CertThrough_le hA hB,
    card_arm2CertThrough_le hA hB]
  omega

/-- After both earliest clocks have arrived, extending the
horizon by one clock adds exactly one both clock. -/
theorem card_both_succ_of_max_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.range (J + 1 + 1))).card =
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.range (J + 1))).card + 1 := by
  rw [card_bothCertThrough_le hA hB,
    card_bothCertThrough_le hA hB]
  omega

/-- After both earliest clocks have arrived, the exactly-one
duration saturates. -/
theorem card_exactlyOne_succ_of_max_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.range (J + 1 + 1))).card =
      (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.range (J + 1))).card := by
  rw [card_exactlyOneCertThrough_le hA hB,
    card_exactlyOneCertThrough_le hA hB]
  omega

/-- After both earliest clocks have arrived, the neither
duration saturates. -/
theorem card_neither_succ_of_max_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K)
    (hJ : max A B ≤ J) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.range (J + 1 + 1))).card =
      (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.range (J + 1))).card := by
  rw [card_neitherCertThrough_le hA hB,
    card_neitherCertThrough_le hA hB]
  omega

/-- The arm-1 duration is monotone in the horizon. -/
theorem card_arm1_mono_horizon
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.range (J + 1))).card ≤
      (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.range (K + 1))).card := by
  rw [card_arm1CertThrough_le hA hB,
    card_arm1CertThrough_le hA hB]
  omega

/-- The both duration is monotone in the horizon. -/
theorem card_both_mono_horizon
    {r A B J K : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K', K' < A → ¬ Arm1CertThrough r K')
    (hB : Arm2CertThrough r B ∧
      ∀ K', K' < B → ¬ Arm2CertThrough r K')
    (hJK : J ≤ K) :
    (Finset.filter (fun L => BothCertThrough r L)
        (Finset.range (J + 1))).card ≤
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.range (K + 1))).card := by
  rw [card_bothCertThrough_le hA hB,
    card_bothCertThrough_le hA hB]
  omega

/-- Source parameterization: from a both clock, there are
earliest arm clocks `A B ≤ J` recovered from their durations,
with exactly-one duration equal to their spread and duration
comparison recovering their order. -/
theorem exists_arm_duration_recovery_param
    {low t J : ℕ}
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ A B, A ≤ J ∧ B ≤ J ∧
      A = J + 1 -
        (Finset.filter
            (fun L => Arm1CertThrough
              (230 + 256 * low + 65536 * t) L)
            (Finset.range (J + 1))).card ∧
      B = J + 1 -
        (Finset.filter
            (fun L => Arm2CertThrough
              (230 + 256 * low + 65536 * t) L)
            (Finset.range (J + 1))).card ∧
      (Finset.filter
            (fun L => ExactlyOneCertThrough
              (230 + 256 * low + 65536 * t) L)
            (Finset.range (J + 1))).card =
        (A - B) + (B - A) ∧
      ((Finset.filter
            (fun L => Arm2CertThrough
              (230 + 256 * low + 65536 * t) L)
            (Finset.range (J + 1))).card <
        (Finset.filter
            (fun L => Arm1CertThrough
              (230 + 256 * low + 65536 * t) L)
            (Finset.range (J + 1))).card ↔ A < B) := by
  obtain ⟨A, ⟨hAJ, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBJ, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  refine ⟨A, B, hAJ, hBJ, ?_, ?_, ?_, ?_⟩
  · exact earliest_arm1_clock_eq_of_le_card
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hAJ
  · exact earliest_arm2_clock_eq_of_le_card
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ hBJ
  · exact card_exactlyOne_eq_arm_clock_spread_of_max_le
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ (by omega)
  · exact card_arm2_lt_card_arm1_iff_arm_clock_lt_of_max_le
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩ (by omega)

end B17SlopeTests

#print axioms B17SlopeTests.earliest_arm1_clock_eq_of_le_card
#print axioms B17SlopeTests.earliest_arm2_clock_eq_of_le_card
#print axioms B17SlopeTests.min_arm_clocks_eq_card_neither_of_le
#print axioms B17SlopeTests.max_arm_clocks_eq_of_le_card_both
#print axioms
  B17SlopeTests.card_exactlyOne_eq_arm_clock_spread_of_max_le
#print axioms B17SlopeTests.card_arm1Only_eq_sub_of_max_le
#print axioms B17SlopeTests.card_arm2Only_eq_sub_of_max_le
#print axioms
  B17SlopeTests.card_arm_durations_eq_iff_arm_clocks_eq_of_max_le
#print axioms
  B17SlopeTests.card_arm2_lt_card_arm1_iff_arm_clock_lt_of_max_le
#print axioms
  B17SlopeTests.card_arm1_lt_card_arm2_iff_arm_clock_lt_of_max_le
#print axioms B17SlopeTests.card_both_succ_of_max_le
#print axioms B17SlopeTests.card_exactlyOne_succ_of_max_le
#print axioms B17SlopeTests.card_neither_succ_of_max_le
#print axioms B17SlopeTests.card_arm1_mono_horizon
#print axioms B17SlopeTests.card_both_mono_horizon
#print axioms B17SlopeTests.exists_arm_duration_recovery_param
