import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmCountClocks

/-!
# B17 slope tests: how many clocks have each certifying-arm count

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  If `A` and `B` are the earliest arm-1 and
arm-2 certification clocks, then among the clocks `L ≤ J`
(under the arm bounds `J ≤ 48`, `J ≤ 11 + S`) the number with
certifying-arm count `0` is `min (J+1) (min A B)`, the number
with count `1` is `min (J+1) (max A B) - min A B`, and the
number with count `2` is `J + 1 - max A B`.  In particular an
exactly-one clock at or before `J` exists iff the earlier
earliest clock is at or before `J` and the two earliest clocks
differ.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Number of clocks `L ≤ J` with certifying-arm count `0`. -/
theorem card_count_eq_zero_le
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => twoArmCertCount r S L = 0)
      (Finset.range (J + 1))).card =
      min (J + 1) (min A B) := by
  have hset : Finset.filter
        (fun L => twoArmCertCount r S L = 0)
        (Finset.range (J + 1)) =
      Finset.Ico 0 (min (J + 1) (min A B)) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico, zero_le, true_and]
    constructor
    · rintro ⟨hLJ, hcount⟩
      have h := (twoArmCertCount_eq_zero_iff_lt_min_arm_clocks
        hr (by omega) (by omega) hA hB).mp hcount
      omega
    · intro hL
      have hLJ : L ≤ J := by omega
      refine ⟨by omega, ?_⟩
      exact (twoArmCertCount_eq_zero_iff_lt_min_arm_clocks
        hr (by omega) (by omega) hA hB).mpr (by omega)
  rw [hset, Nat.card_Ico]
  simp

/-- Number of clocks `L ≤ J` with certifying-arm count `1`:
the length of the exactly-one phase truncated at `J`. -/
theorem card_count_eq_one_le
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => twoArmCertCount r S L = 1)
      (Finset.range (J + 1))).card =
      min (J + 1) (max A B) - min A B := by
  have hset : Finset.filter
        (fun L => twoArmCertCount r S L = 1)
        (Finset.range (J + 1)) =
      Finset.Ico (min A B) (min (J + 1) (max A B)) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico]
    constructor
    · rintro ⟨hLJ, hcount⟩
      have h := (twoArmCertCount_eq_one_iff_between_arm_clocks
        hr (by omega) (by omega) hA hB).mp hcount
      omega
    · intro hL
      have hLJ : L ≤ J := by omega
      refine ⟨by omega, ?_⟩
      exact (twoArmCertCount_eq_one_iff_between_arm_clocks
        hr (by omega) (by omega) hA hB).mpr ⟨hL.1, by omega⟩
  rw [hset, Nat.card_Ico]

/-- Number of clocks `L ≤ J` with certifying-arm count `2`. -/
theorem card_count_eq_two_le
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => twoArmCertCount r S L = 2)
      (Finset.range (J + 1))).card =
      J + 1 - max A B := by
  have hset : Finset.filter
        (fun L => twoArmCertCount r S L = 2)
        (Finset.range (J + 1)) =
      Finset.Ico (max A B) (J + 1) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico]
    constructor
    · rintro ⟨hLJ, hcount⟩
      have h := (twoArmCertCount_eq_two_iff_max_arm_clocks_le
        hr (by omega) (by omega) hA hB).mp hcount
      omega
    · intro hL
      have hLJ : L ≤ J := by omega
      refine ⟨by omega, ?_⟩
      exact (twoArmCertCount_eq_two_iff_max_arm_clocks_le
        hr (by omega) (by omega) hA hB).mpr hL.1
  rw [hset, Nat.card_Ico]

/-- The three phase counts exhaust the `J + 1` clocks. -/
theorem card_count_phases_sum
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (Finset.filter (fun L => twoArmCertCount r S L = 0)
        (Finset.range (J + 1))).card +
      (Finset.filter (fun L => twoArmCertCount r S L = 1)
        (Finset.range (J + 1))).card +
      (Finset.filter (fun L => twoArmCertCount r S L = 2)
        (Finset.range (J + 1))).card = J + 1 := by
  rw [card_count_eq_zero_le hr hJ hJS hA hB,
    card_count_eq_one_le hr hJ hJS hA hB,
    card_count_eq_two_le hr hJ hJS hA hB]
  omega

/-- An exactly-one clock at or before `J` exists iff the
earlier earliest arm clock is at or before `J` and the two
earliest arm clocks differ. -/
theorem exists_count_eq_one_le_iff
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∃ L, L ≤ J ∧ twoArmCertCount r S L = 1) ↔
      min A B ≤ J ∧ A ≠ B := by
  constructor
  · rintro ⟨L, hLJ, hcount⟩
    have h := (twoArmCertCount_eq_one_iff_between_arm_clocks
      hr (by omega) (by omega) hA hB).mp hcount
    refine ⟨by omega, ?_⟩
    intro hEq
    omega
  · rintro ⟨hmin, hne⟩
    refine ⟨min A B, hmin, ?_⟩
    rw [twoArmCertCount_eq_one_iff_between_arm_clocks
      hr (by omega) (by omega) hA hB]
    refine ⟨le_rfl, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      exact h
    · rw [min_eq_right h.le, max_eq_left h.le]
      exact h

/-- Source parameterization: from a both clock within the
arm bounds, there are earliest arm clocks `A B ≤ J` whose
min/max give the numbers of count-`0`, count-`1` and
count-`2` clocks at or before `J`. -/
theorem exists_arm_clock_count_duration_param
    {low t S J : ℕ}
    (hJ : J ≤ min 48 (11 + S))
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ A B, A ≤ J ∧ B ≤ J ∧
      (Finset.filter
          (fun L => twoArmCertCount
            (230 + 256 * low + 65536 * t) S L = 0)
          (Finset.range (J + 1))).card =
        min (J + 1) (min A B) ∧
      (Finset.filter
          (fun L => twoArmCertCount
            (230 + 256 * low + 65536 * t) S L = 1)
          (Finset.range (J + 1))).card =
        min (J + 1) (max A B) - min A B ∧
      (Finset.filter
          (fun L => twoArmCertCount
            (230 + 256 * low + 65536 * t) S L = 2)
          (Finset.range (J + 1))).card =
        J + 1 - max A B := by
  obtain ⟨A, ⟨hAJ, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBJ, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  have hJ48 : J ≤ 48 := le_trans hJ (min_le_left 48 (11 + S))
  have hJS : J ≤ 11 + S := le_trans hJ (min_le_right 48 (11 + S))
  exact ⟨A, B, hAJ, hBJ,
    card_count_eq_zero_le (by omega) hJ48 hJS
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩,
    card_count_eq_one_le (by omega) hJ48 hJS
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩,
    card_count_eq_two_le (by omega) hJ48 hJS
      ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩⟩

end B17SlopeTests

#print axioms B17SlopeTests.card_count_eq_zero_le
#print axioms B17SlopeTests.card_count_eq_one_le
#print axioms B17SlopeTests.card_count_eq_two_le
#print axioms B17SlopeTests.card_count_phases_sum
#print axioms B17SlopeTests.exists_count_eq_one_le_iff
#print axioms
  B17SlopeTests.exists_arm_clock_count_duration_param
