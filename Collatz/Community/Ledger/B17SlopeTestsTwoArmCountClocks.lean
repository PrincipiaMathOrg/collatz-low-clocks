import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmPhasePartition

/-!
# B17 slope tests: certifying-arm count by earliest arm clocks

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  If `A` and `B` are the earliest arm-1 and
arm-2 certification clocks, then under the arm hypotheses the
certifying-arm count is `0` exactly before `min A B`, `1`
exactly on the half-open interval from `min A B` to
`max A B`, and `2` exactly from `max A B` onward.  Hence an
exactly-one clock exists iff the earliest arm clocks differ,
and an arm-only clock of a given type exists iff that arm's
earliest clock is strictly earlier.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- The count is `0` exactly before the earlier earliest
arm clock, under the arm hypotheses. -/
theorem twoArmCertCount_eq_zero_iff_lt_min_arm_clocks
    {r S A B L : ℕ} (hr : 230 ≤ r) (hL : L ≤ 48)
    (hLS : L ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    twoArmCertCount r S L = 0 ↔ L < min A B := by
  rw [← neitherCertThrough_iff_count_eq_zero hr hL hLS]
  exact neitherCertThrough_iff_lt_min_arm_clocks hA hB

/-- The count is `1` exactly between the earliest arm
clocks, under the arm hypotheses. -/
theorem twoArmCertCount_eq_one_iff_between_arm_clocks
    {r S A B L : ℕ} (hr : 230 ≤ r) (hL : L ≤ 48)
    (hLS : L ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    twoArmCertCount r S L = 1 ↔
      min A B ≤ L ∧ L < max A B := by
  rw [← exactlyOneCertThrough_iff_count_eq_one hr hL hLS]
  exact exactlyOneCertThrough_iff_between_arm_clocks hA hB

/-- The count is `2` exactly from the later earliest arm
clock onward, under the arm hypotheses. -/
theorem twoArmCertCount_eq_two_iff_max_arm_clocks_le
    {r S A B L : ℕ} (hr : 230 ≤ r) (hL : L ≤ 48)
    (hLS : L ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    twoArmCertCount r S L = 2 ↔ max A B ≤ L := by
  rw [← bothCertThrough_iff_count_eq_two hr hL hLS]
  exact bothCertThrough_iff_max_arm_clocks_le hA hB

/-- An exactly-one clock exists iff the earliest arm
clocks differ. -/
theorem exists_exactlyOneCertThrough_iff_arm_clocks_ne
    {r A B : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∃ L, ExactlyOneCertThrough r L) ↔ A ≠ B := by
  constructor
  · rintro ⟨L, hL⟩ hEq
    have h := (exactlyOneCertThrough_iff_between_arm_clocks
      hA hB).mp hL
    omega
  · intro hne
    refine ⟨min A B, ?_⟩
    rw [exactlyOneCertThrough_iff_between_arm_clocks hA hB]
    constructor
    · exact le_rfl
    · rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]
        exact h
      · rw [min_eq_right h.le, max_eq_left h.le]
        exact h

/-- An arm1-only clock exists iff arm 1's earliest clock
is strictly earlier. -/
theorem exists_arm1OnlyCertThrough_iff_arm_clock_lt
    {r A B : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∃ L, Arm1OnlyCertThrough r L) ↔ A < B := by
  constructor
  · rintro ⟨L, hL⟩
    have h := (arm1OnlyCertThrough_iff_between_arm_clocks
      hA hB).mp hL
    omega
  · intro h
    exact ⟨A, (arm1OnlyCertThrough_iff_between_arm_clocks
      hA hB).mpr ⟨le_rfl, h⟩⟩

/-- An arm2-only clock exists iff arm 2's earliest clock
is strictly earlier. -/
theorem exists_arm2OnlyCertThrough_iff_arm_clock_lt
    {r A B : ℕ}
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∃ L, Arm2OnlyCertThrough r L) ↔ B < A := by
  constructor
  · rintro ⟨L, hL⟩
    have h := (arm2OnlyCertThrough_iff_between_arm_clocks
      hA hB).mp hL
    omega
  · intro h
    exact ⟨B, (arm2OnlyCertThrough_iff_between_arm_clocks
      hA hB).mpr ⟨le_rfl, h⟩⟩

/-- At the later earliest arm clock the count is `2`,
under the arm hypotheses at that clock. -/
theorem twoArmCertCount_at_max_arm_clocks
    {r S A B : ℕ} (hr : 230 ≤ r) (hL : max A B ≤ 48)
    (hLS : max A B ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    twoArmCertCount r S (max A B) = 2 :=
  (twoArmCertCount_eq_two_iff_max_arm_clocks_le
    hr hL hLS hA hB).mpr le_rfl

/-- At the earlier earliest arm clock the count is `1`
when the clocks differ and `2` when they agree, under the
arm hypotheses at that clock. -/
theorem twoArmCertCount_at_min_arm_clocks
    {r S A B : ℕ} (hr : 230 ≤ r) (hL : min A B ≤ 48)
    (hLS : min A B ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (A ≠ B → twoArmCertCount r S (min A B) = 1) ∧
      (A = B → twoArmCertCount r S (min A B) = 2) := by
  constructor
  · intro hne
    rw [twoArmCertCount_eq_one_iff_between_arm_clocks
      hr hL hLS hA hB]
    refine ⟨le_rfl, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact h
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact h
  · intro hEq
    subst hEq
    rw [twoArmCertCount_eq_two_iff_max_arm_clocks_le
      hr hL hLS hA hB]
    simp

/-- Source parameterization: from a both clock within the
arm bounds, there are earliest arm clocks `A B ≤ J` such
that every clock `L ≤ J` has count `0`, `1`, or `2`
exactly according as it lies before `min A B`, between
the clocks, or from `max A B` onward. -/
theorem exists_arm_clock_count_partition_param
    {low t S J : ℕ}
    (hJ : J ≤ min 48 (11 + S))
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ A B, A ≤ J ∧ B ≤ J ∧ ∀ L, L ≤ J →
      (twoArmCertCount (230 + 256 * low + 65536 * t) S L = 0 ↔
        L < min A B) ∧
      (twoArmCertCount (230 + 256 * low + 65536 * t) S L = 1 ↔
        min A B ≤ L ∧ L < max A B) ∧
      (twoArmCertCount (230 + 256 * low + 65536 * t) S L = 2 ↔
        max A B ≤ L) := by
  obtain ⟨A, ⟨hAJ, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBJ, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  refine ⟨A, B, hAJ, hBJ, fun L hLJ => ?_⟩
  have hL48 : L ≤ 48 :=
    le_trans hLJ (le_trans hJ (min_le_left 48 (11 + S)))
  have hLS : L ≤ 11 + S :=
    le_trans hLJ (le_trans hJ (min_le_right 48 (11 + S)))
  exact ⟨twoArmCertCount_eq_zero_iff_lt_min_arm_clocks
      (by omega) hL48 hLS ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩,
    twoArmCertCount_eq_one_iff_between_arm_clocks
      (by omega) hL48 hLS ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩,
    twoArmCertCount_eq_two_iff_max_arm_clocks_le
      (by omega) hL48 hLS ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩⟩

end B17SlopeTests

#print axioms
  B17SlopeTests.twoArmCertCount_eq_zero_iff_lt_min_arm_clocks
#print axioms
  B17SlopeTests.twoArmCertCount_eq_one_iff_between_arm_clocks
#print axioms
  B17SlopeTests.twoArmCertCount_eq_two_iff_max_arm_clocks_le
#print axioms
  B17SlopeTests.exists_exactlyOneCertThrough_iff_arm_clocks_ne
#print axioms
  B17SlopeTests.exists_arm1OnlyCertThrough_iff_arm_clock_lt
#print axioms
  B17SlopeTests.exists_arm2OnlyCertThrough_iff_arm_clock_lt
#print axioms B17SlopeTests.twoArmCertCount_at_max_arm_clocks
#print axioms B17SlopeTests.twoArmCertCount_at_min_arm_clocks
#print axioms
  B17SlopeTests.exists_arm_clock_count_partition_param
