import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmClockTrichotomy

/-!
# B17 slope tests: phase partition by earliest arm clocks

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  If `A` and `B` are the earliest arm-1 and
arm-2 certification clocks, then every clock `L` lies in
exactly one of three phases: neither arm before `min A B`,
exactly one arm from `min A B` up to but not including
`max A B`, and both arms from `max A B` onward.  The two
arm-only phases are likewise the intervals `A ≤ L < B` and
`B ≤ L < A`.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Arm 1 certifies through `L` iff its earliest clock is
at most `L`. -/
theorem arm1CertThrough_iff_le_earliest {r A L : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K) :
    Arm1CertThrough r L ↔ A ≤ L := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact hA.2 L hlt h
  · intro hle
    exact arm1CertThrough_mono hle hA.1

/-- Arm 2 certifies through `L` iff its earliest clock is
at most `L`. -/
theorem arm2CertThrough_iff_le_earliest {r B L : ℕ}
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    Arm2CertThrough r L ↔ B ≤ L := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact hB.2 L hlt h
  · intro hle
    exact arm2CertThrough_mono hle hB.1

/-- Neither arm certifies exactly before the earlier of the
two earliest arm clocks. -/
theorem neitherCertThrough_iff_lt_min_arm_clocks
    {r A B L : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    NeitherCertThrough r L ↔ L < min A B := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    rcases le_total A B with hAB | hBA
    · rw [min_eq_left hAB] at hle
      exact h (Or.inl
        ((arm1CertThrough_iff_le_earliest hA).mpr hle))
    · rw [min_eq_right hBA] at hle
      exact h (Or.inr
        ((arm2CertThrough_iff_le_earliest hB).mpr hle))
  · intro hlt h
    rcases h with h1 | h2
    · have hAL : A ≤ L :=
        (arm1CertThrough_iff_le_earliest hA).mp h1
      omega
    · have hBL : B ≤ L :=
        (arm2CertThrough_iff_le_earliest hB).mp h2
      omega

/-- Exactly one arm certifies exactly on the half-open
interval between the earliest arm clocks. -/
theorem exactlyOneCertThrough_iff_between_arm_clocks
    {r A B L : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    ExactlyOneCertThrough r L ↔
      min A B ≤ L ∧ L < max A B := by
  constructor
  · rintro ⟨hEither, hNotBoth⟩
    constructor
    · by_contra hlt
      push Not at hlt
      exact (neitherCertThrough_iff_lt_min_arm_clocks
        hA hB).mpr hlt hEither
    · by_contra hle
      push Not at hle
      exact hNotBoth
        ⟨(arm1CertThrough_iff_le_earliest hA).mpr
            (le_trans (le_max_left A B) hle),
          (arm2CertThrough_iff_le_earliest hB).mpr
            (le_trans (le_max_right A B) hle)⟩
  · rintro ⟨hmin, hmax⟩
    rcases le_total A B with hAB | hBA
    · rw [min_eq_left hAB] at hmin
      rw [max_eq_right hAB] at hmax
      refine ⟨Or.inl
        ((arm1CertThrough_iff_le_earliest hA).mpr hmin), ?_⟩
      intro hBoth
      have hBL : B ≤ L :=
        (arm2CertThrough_iff_le_earliest hB).mp hBoth.2
      omega
    · rw [min_eq_right hBA] at hmin
      rw [max_eq_left hBA] at hmax
      refine ⟨Or.inr
        ((arm2CertThrough_iff_le_earliest hB).mpr hmin), ?_⟩
      intro hBoth
      have hAL : A ≤ L :=
        (arm1CertThrough_iff_le_earliest hA).mp hBoth.1
      omega

/-- Both arms certify exactly from the later of the two
earliest arm clocks onward. -/
theorem bothCertThrough_iff_max_arm_clocks_le
    {r A B L : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    BothCertThrough r L ↔ max A B ≤ L := by
  constructor
  · intro h
    apply max_le
    · exact (arm1CertThrough_iff_le_earliest hA).mp h.1
    · exact (arm2CertThrough_iff_le_earliest hB).mp h.2
  · intro hle
    exact ⟨(arm1CertThrough_iff_le_earliest hA).mpr
        (le_trans (le_max_left A B) hle),
      (arm2CertThrough_iff_le_earliest hB).mpr
        (le_trans (le_max_right A B) hle)⟩

/-- Arm1-only is exactly the interval `A ≤ L < B`. -/
theorem arm1OnlyCertThrough_iff_between_arm_clocks
    {r A B L : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    Arm1OnlyCertThrough r L ↔ A ≤ L ∧ L < B := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(arm1CertThrough_iff_le_earliest hA).mp h1, ?_⟩
    by_contra hle
    push Not at hle
    exact h2 ((arm2CertThrough_iff_le_earliest hB).mpr hle)
  · rintro ⟨hAL, hLB⟩
    refine ⟨(arm1CertThrough_iff_le_earliest hA).mpr hAL, ?_⟩
    intro h2
    have hBL : B ≤ L :=
      (arm2CertThrough_iff_le_earliest hB).mp h2
    omega

/-- Arm2-only is exactly the interval `B ≤ L < A`. -/
theorem arm2OnlyCertThrough_iff_between_arm_clocks
    {r A B L : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    Arm2OnlyCertThrough r L ↔ B ≤ L ∧ L < A := by
  constructor
  · rintro ⟨h2, h1⟩
    refine ⟨(arm2CertThrough_iff_le_earliest hB).mp h2, ?_⟩
    by_contra hle
    push Not at hle
    exact h1 ((arm1CertThrough_iff_le_earliest hA).mpr hle)
  · rintro ⟨hBL, hLA⟩
    refine ⟨(arm2CertThrough_iff_le_earliest hB).mpr hBL, ?_⟩
    intro h1
    have hAL : A ≤ L :=
      (arm1CertThrough_iff_le_earliest hA).mp h1
    omega

/-- Source parameterization: from a both clock, there are
earliest arm clocks `A B ≤ J` whose min/max partition every
clock into neither, exactly-one, and both phases. -/
theorem exists_arm_clock_phase_partition_param
    {low t J : ℕ}
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ A B, A ≤ J ∧ B ≤ J ∧ ∀ L,
      (NeitherCertThrough (230 + 256 * low + 65536 * t) L ↔
        L < min A B) ∧
      (ExactlyOneCertThrough
          (230 + 256 * low + 65536 * t) L ↔
        min A B ≤ L ∧ L < max A B) ∧
      (BothCertThrough (230 + 256 * low + 65536 * t) L ↔
        max A B ≤ L) := by
  obtain ⟨A, ⟨hAJ, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBJ, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  exact ⟨A, B, hAJ, hBJ, fun L =>
    ⟨neitherCertThrough_iff_lt_min_arm_clocks
        ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩,
      exactlyOneCertThrough_iff_between_arm_clocks
        ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩,
      bothCertThrough_iff_max_arm_clocks_le
        ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩⟩⟩

end B17SlopeTests

#print axioms B17SlopeTests.arm1CertThrough_iff_le_earliest
#print axioms B17SlopeTests.arm2CertThrough_iff_le_earliest
#print axioms
  B17SlopeTests.neitherCertThrough_iff_lt_min_arm_clocks
#print axioms
  B17SlopeTests.exactlyOneCertThrough_iff_between_arm_clocks
#print axioms
  B17SlopeTests.bothCertThrough_iff_max_arm_clocks_le
#print axioms
  B17SlopeTests.arm1OnlyCertThrough_iff_between_arm_clocks
#print axioms
  B17SlopeTests.arm2OnlyCertThrough_iff_between_arm_clocks
#print axioms
  B17SlopeTests.exists_arm_clock_phase_partition_param
