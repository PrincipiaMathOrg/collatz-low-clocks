import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmCountPow

/-!
# B17 slope tests: arm-duration cardinalities

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  This is not another fixed moment: the
uniform-power slice closed that family.  Here, if `A` and `B`
are the earliest arm-1 and arm-2 certification clocks, we count
how many clocks `L ≤ J` lie in each arm phase: arm 1, arm 2,
either, both, neither, exactly one, arm1-only and arm2-only.
All counts are truncated interval lengths in `A`, `B` and `J`,
with inclusion-exclusion and the arm-only decomposition of the
exactly-one phase.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

open scoped Classical

private theorem card_filter_range_interval
    {P : ℕ → Prop} [DecidablePred P] {a b J : ℕ}
    (hP : ∀ L, L ≤ J → (P L ↔ a ≤ L ∧ L < b)) :
    (Finset.filter P (Finset.range (J + 1))).card =
      min (J + 1) b - min (J + 1) a := by
  have hset : Finset.filter P (Finset.range (J + 1)) =
      Finset.Ico a (min (J + 1) b) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico]
    constructor
    · rintro ⟨hLJ, hPL⟩
      exact ⟨(hP L (by omega)).mp hPL |>.1, by
        have := (hP L (by omega)).mp hPL |>.2
        omega⟩
    · rintro ⟨haL, hL⟩
      refine ⟨by omega, (hP L (by omega)).mpr ⟨haL, by omega⟩⟩
  rw [hset, Nat.card_Ico]
  omega

/-- Number of clocks `L ≤ J` through which arm 1 certifies. -/
theorem card_arm1CertThrough_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (_hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
      (Finset.range (J + 1))).card =
      J + 1 - min (J + 1) A := by
  have h := card_filter_range_interval
    (P := fun L => Arm1CertThrough r L) (a := A)
    (b := J + 1) (J := J) (fun L _hLJ => by
      constructor
      · intro hL
        exact ⟨(arm1CertThrough_iff_le_earliest hA).mp hL,
          by omega⟩
      · intro hL
        exact (arm1CertThrough_iff_le_earliest hA).mpr hL.1)
  simpa using h

/-- Number of clocks `L ≤ J` through which arm 2 certifies. -/
theorem card_arm2CertThrough_le
    {r A B J : ℕ}
    (_hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => Arm2CertThrough r L)
      (Finset.range (J + 1))).card =
      J + 1 - min (J + 1) B := by
  have h := card_filter_range_interval
    (P := fun L => Arm2CertThrough r L) (a := B)
    (b := J + 1) (J := J) (fun L _hLJ => by
      constructor
      · intro hL
        exact ⟨(arm2CertThrough_iff_le_earliest hB).mp hL,
          by omega⟩
      · intro hL
        exact (arm2CertThrough_iff_le_earliest hB).mpr hL.1)
  simpa using h

/-- Number of clocks `L ≤ J` through which either arm
certifies. -/
theorem card_eitherCertThrough_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => EitherCertThrough r L)
      (Finset.range (J + 1))).card =
      J + 1 - min (J + 1) (min A B) := by
  have h := card_filter_range_interval
    (P := fun L => EitherCertThrough r L) (a := min A B)
    (b := J + 1) (J := J) (fun L _hLJ => by
      constructor
      · intro hL
        refine ⟨?_, by omega⟩
        rcases eitherCertThrough_iff_arm.mp hL with h1 | h2
        · have := (arm1CertThrough_iff_le_earliest hA).mp h1
          omega
        · have := (arm2CertThrough_iff_le_earliest hB).mp h2
          omega
      · intro hL
        rcases le_total A B with hAB | hBA
        · exact eitherCertThrough_iff_arm.mpr (Or.inl
            ((arm1CertThrough_iff_le_earliest hA).mpr (by omega)))
        · exact eitherCertThrough_iff_arm.mpr (Or.inr
            ((arm2CertThrough_iff_le_earliest hB).mpr (by omega))))
  simpa using h

/-- Number of clocks `L ≤ J` through which both arms
certify. -/
theorem card_bothCertThrough_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => BothCertThrough r L)
      (Finset.range (J + 1))).card =
      J + 1 - min (J + 1) (max A B) := by
  have h := card_filter_range_interval
    (P := fun L => BothCertThrough r L) (a := max A B)
    (b := J + 1) (J := J) (fun L _hLJ => by
      constructor
      · intro hL
        exact ⟨(bothCertThrough_iff_max_arm_clocks_le
          hA hB).mp hL, by omega⟩
      · intro hL
        exact (bothCertThrough_iff_max_arm_clocks_le
          hA hB).mpr hL.1)
  simpa using h

/-- Number of clocks `L ≤ J` through which neither arm
certifies. -/
theorem card_neitherCertThrough_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => NeitherCertThrough r L)
      (Finset.range (J + 1))).card =
      min (J + 1) (min A B) := by
  have h := card_filter_range_interval
    (P := fun L => NeitherCertThrough r L) (a := 0)
    (b := min A B) (J := J) (fun L _hLJ => by
      constructor
      · intro hL
        exact ⟨Nat.zero_le L,
          (neitherCertThrough_iff_lt_min_arm_clocks
            hA hB).mp hL⟩
      · intro hL
        exact (neitherCertThrough_iff_lt_min_arm_clocks
          hA hB).mpr hL.2)
  simpa using h

/-- Number of clocks `L ≤ J` through which exactly one arm
certifies. -/
theorem card_exactlyOneCertThrough_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
      (Finset.range (J + 1))).card =
      min (J + 1) (max A B) - min (J + 1) (min A B) :=
  card_filter_range_interval
    (P := fun L => ExactlyOneCertThrough r L)
    (a := min A B) (b := max A B) (J := J)
    (fun L _hLJ => exactlyOneCertThrough_iff_between_arm_clocks
      hA hB)

/-- Number of clocks `L ≤ J` in the arm1-only phase. -/
theorem card_arm1OnlyCertThrough_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
      (Finset.range (J + 1))).card =
      min (J + 1) B - min (J + 1) A :=
  card_filter_range_interval
    (P := fun L => Arm1OnlyCertThrough r L)
    (a := A) (b := B) (J := J)
    (fun L _hLJ => arm1OnlyCertThrough_iff_between_arm_clocks
      hA hB)

/-- Number of clocks `L ≤ J` in the arm2-only phase. -/
theorem card_arm2OnlyCertThrough_le
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => Arm2OnlyCertThrough r L)
      (Finset.range (J + 1))).card =
      min (J + 1) A - min (J + 1) B :=
  card_filter_range_interval
    (P := fun L => Arm2OnlyCertThrough r L)
    (a := B) (b := A) (J := J)
    (fun L _hLJ => arm2OnlyCertThrough_iff_between_arm_clocks
      hA hB)

/-- Inclusion-exclusion for the two arm durations. -/
theorem card_arm_durations_inclusion_exclusion
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => Arm1CertThrough r L)
        (Finset.range (J + 1))).card +
      (Finset.filter (fun L => Arm2CertThrough r L)
        (Finset.range (J + 1))).card =
    (Finset.filter (fun L => EitherCertThrough r L)
        (Finset.range (J + 1))).card +
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.range (J + 1))).card := by
  rw [card_arm1CertThrough_le hA hB,
    card_arm2CertThrough_le hA hB,
    card_eitherCertThrough_le hA hB,
    card_bothCertThrough_le hA hB]
  omega

/-- The two arm-only durations sum to the exactly-one
duration. -/
theorem card_armOnly_durations_sum
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => Arm1OnlyCertThrough r L)
        (Finset.range (J + 1))).card +
      (Finset.filter (fun L => Arm2OnlyCertThrough r L)
        (Finset.range (J + 1))).card =
    (Finset.filter (fun L => ExactlyOneCertThrough r L)
      (Finset.range (J + 1))).card := by
  rw [card_arm1OnlyCertThrough_le hA hB,
    card_arm2OnlyCertThrough_le hA hB,
    card_exactlyOneCertThrough_le hA hB]
  omega

/-- Neither, exactly-one and both durations exhaust the
`J + 1` clocks. -/
theorem card_phase_durations_sum
    {r A B J : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => NeitherCertThrough r L)
        (Finset.range (J + 1))).card +
      (Finset.filter (fun L => ExactlyOneCertThrough r L)
        (Finset.range (J + 1))).card +
      (Finset.filter (fun L => BothCertThrough r L)
        (Finset.range (J + 1))).card = J + 1 := by
  rw [card_neitherCertThrough_le hA hB,
    card_exactlyOneCertThrough_le hA hB,
    card_bothCertThrough_le hA hB]
  omega

/-- Source parameterization: from a both clock, there are
earliest arm clocks `A B ≤ J` giving all arm-phase durations
at or before `J`. -/
theorem exists_arm_duration_cards_param
    {low t J : ℕ}
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ A B, A ≤ J ∧ B ≤ J ∧
      (Finset.filter
          (fun L => Arm1CertThrough
            (230 + 256 * low + 65536 * t) L)
          (Finset.range (J + 1))).card = J + 1 - A ∧
      (Finset.filter
          (fun L => Arm2CertThrough
            (230 + 256 * low + 65536 * t) L)
          (Finset.range (J + 1))).card = J + 1 - B ∧
      (Finset.filter
          (fun L => EitherCertThrough
            (230 + 256 * low + 65536 * t) L)
          (Finset.range (J + 1))).card =
        J + 1 - min A B ∧
      (Finset.filter
          (fun L => BothCertThrough
            (230 + 256 * low + 65536 * t) L)
          (Finset.range (J + 1))).card =
        J + 1 - max A B ∧
      (Finset.filter
          (fun L => ExactlyOneCertThrough
            (230 + 256 * low + 65536 * t) L)
          (Finset.range (J + 1))).card =
        max A B - min A B := by
  obtain ⟨A, ⟨hAJ, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBJ, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  refine ⟨A, B, hAJ, hBJ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_arm1CertThrough_le ⟨hA, hAbefore⟩
      ⟨hB, hBbefore⟩]
    omega
  · rw [card_arm2CertThrough_le ⟨hA, hAbefore⟩
      ⟨hB, hBbefore⟩]
    omega
  · rw [card_eitherCertThrough_le ⟨hA, hAbefore⟩
      ⟨hB, hBbefore⟩]
    omega
  · rw [card_bothCertThrough_le ⟨hA, hAbefore⟩
      ⟨hB, hBbefore⟩]
    omega
  · rw [card_exactlyOneCertThrough_le ⟨hA, hAbefore⟩
      ⟨hB, hBbefore⟩]
    omega

end B17SlopeTests

#print axioms B17SlopeTests.card_arm1CertThrough_le
#print axioms B17SlopeTests.card_arm2CertThrough_le
#print axioms B17SlopeTests.card_eitherCertThrough_le
#print axioms B17SlopeTests.card_bothCertThrough_le
#print axioms B17SlopeTests.card_neitherCertThrough_le
#print axioms B17SlopeTests.card_exactlyOneCertThrough_le
#print axioms B17SlopeTests.card_arm1OnlyCertThrough_le
#print axioms B17SlopeTests.card_arm2OnlyCertThrough_le
#print axioms
  B17SlopeTests.card_arm_durations_inclusion_exclusion
#print axioms B17SlopeTests.card_armOnly_durations_sum
#print axioms B17SlopeTests.card_phase_durations_sum
#print axioms B17SlopeTests.exists_arm_duration_cards_param
