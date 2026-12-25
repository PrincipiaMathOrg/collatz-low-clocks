import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmCountFourth

/-!
# B17 slope tests: fifth moment and deficit fifth power of the count

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  If `A` and `B` are the earliest arm-1 and
arm-2 certification clocks, then pointwise the fifth power of
the certifying-arm count is the sum of the two arm indicators
plus thirty times the both-arm indicator, and `(2 - count)^4`
is sixteen times the neither indicator plus the exactly-one
indicator.  Summing over `L ≤ J` (under `J ≤ 48`,
`J ≤ 11 + S`) gives closed forms in the truncated arm
contributions and the phase cardinalities, fourth/fifth moment
comparison, and the zero / positive / maximal
characterizations.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Pointwise fifth power: arm indicators plus thirty
times the both-arm indicator. -/
theorem twoArmCertCount_fifth_eq
    {r S A B L : ℕ} (hr : 230 ≤ r) (hL : L ≤ 48)
    (hLS : L ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (twoArmCertCount r S L) ^ 5 =
      (if A ≤ L then 1 else 0) +
        (if B ≤ L then 1 else 0) +
        30 * (if max A B ≤ L then 1 else 0) := by
  rw [twoArmCertCount_eq_indicator_add hr hL hLS hA hB]
  by_cases hAL : A ≤ L <;> by_cases hBL : B ≤ L <;>
    simp [hAL, hBL]

/-- Pointwise deficit fourth power: sixteen times the neither
indicator plus the exactly-one indicator. -/
theorem two_sub_twoArmCertCount_fourth_eq
    {r S A B L : ℕ} (hr : 230 ≤ r) (hL : L ≤ 48)
    (hLS : L ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (2 - twoArmCertCount r S L) ^ 4 =
      16 * (if L < min A B then 1 else 0) +
        (if min A B ≤ L ∧ L < max A B then 1 else 0) := by
  rw [twoArmCertCount_eq_indicator_add hr hL hLS hA hB]
  by_cases hAL : A ≤ L <;> by_cases hBL : B ≤ L <;>
    simp [hAL, hBL, lt_min_iff, min_le_iff, lt_max_iff,
      ← not_le]

/-- Sum of fifth powers of counts over `L ≤ J`. -/
theorem sum_twoArmCertCount_fifth_le
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (twoArmCertCount r S L) ^ 5) =
      (J + 1 - min (J + 1) A) +
        (J + 1 - min (J + 1) B) +
        30 * (J + 1 - min (J + 1) (max A B)) := by
  have hcong : (∑ L ∈ Finset.range (J + 1),
        (twoArmCertCount r S L) ^ 5) =
      ∑ L ∈ Finset.range (J + 1),
        ((if A ≤ L then 1 else 0) +
          (if B ≤ L then 1 else 0) +
          30 * (if max A B ≤ L then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro L hL
    rw [Finset.mem_range] at hL
    exact twoArmCertCount_fifth_eq hr (by omega) (by omega)
      hA hB
  rw [hcong, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_indicator_le_range,
    sum_indicator_le_range, sum_indicator_le_range]

/-- The fifth-power sum is the count-`1` cardinality plus
thirty-two times the count-`2` cardinality. -/
theorem sum_twoArmCertCount_fifth_eq_card_one_add_thirty_two_card_two
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (twoArmCertCount r S L) ^ 5) =
      (Finset.filter (fun L => twoArmCertCount r S L = 1)
          (Finset.range (J + 1))).card +
        32 * (Finset.filter
          (fun L => twoArmCertCount r S L = 2)
          (Finset.range (J + 1))).card := by
  rw [sum_twoArmCertCount_fifth_le hr hJ hJS hA hB,
    card_count_eq_one_le hr hJ hJS hA hB,
    card_count_eq_two_le hr hJ hJS hA hB]
  omega

/-- The deficit-fourth-power sum is sixteen times the count-`0`
cardinality plus the count-`1` cardinality. -/
theorem sum_two_sub_twoArmCertCount_fourth_le
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (2 - twoArmCertCount r S L) ^ 4) =
      16 * (Finset.filter (fun L => twoArmCertCount r S L = 0)
          (Finset.range (J + 1))).card +
        (Finset.filter (fun L => twoArmCertCount r S L = 1)
          (Finset.range (J + 1))).card := by
  have hcong : (∑ L ∈ Finset.range (J + 1),
        (2 - twoArmCertCount r S L) ^ 4) =
      ∑ L ∈ Finset.range (J + 1),
        (16 * (if twoArmCertCount r S L = 0 then 1 else 0) +
          (if twoArmCertCount r S L = 1 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro L _hL
    have hle := twoArmCertCount_le_two r S L
    by_cases h0 : twoArmCertCount r S L = 0
    · simp [h0]
    · by_cases h1 : twoArmCertCount r S L = 1
      · simp [h0, h1]
      · have h2 : twoArmCertCount r S L = 2 := by omega
        simp [h0, h1, h2]
  rw [hcong, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]
  simp

/-- Fourth/fifth moment comparison over `L ≤ J`. -/
theorem sum_fourth_le_sum_fifth_le_two_mul_sum_fourth
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
        (twoArmCertCount r S L) ^ 4) ≤
        (∑ L ∈ Finset.range (J + 1),
          (twoArmCertCount r S L) ^ 5) ∧
      (∑ L ∈ Finset.range (J + 1),
          (twoArmCertCount r S L) ^ 5) ≤
        2 * (∑ L ∈ Finset.range (J + 1),
          (twoArmCertCount r S L) ^ 4) := by
  rw [sum_twoArmCertCount_fourth_le hr hJ hJS hA hB,
    sum_twoArmCertCount_fifth_le hr hJ hJS hA hB]
  constructor <;> omega

/-- The fifth-power sum over `L ≤ J` is zero iff `J` is
before the earlier earliest arm clock. -/
theorem sum_twoArmCertCount_fifth_eq_zero_iff
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (twoArmCertCount r S L) ^ 5) = 0 ↔
      J < min A B := by
  rw [sum_twoArmCertCount_fifth_le hr hJ hJS hA hB]
  omega

/-- The fifth-power sum over `L ≤ J` is positive iff the
earlier earliest arm clock is at or before `J`. -/
theorem sum_twoArmCertCount_fifth_pos_iff
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    0 < (∑ L ∈ Finset.range (J + 1),
      (twoArmCertCount r S L) ^ 5) ↔
      min A B ≤ J := by
  rw [sum_twoArmCertCount_fifth_le hr hJ hJS hA hB]
  omega

/-- The fifth-power sum over `L ≤ J` is maximal,
`32 * (J + 1)`, iff both earliest arm clocks are `0`. -/
theorem sum_twoArmCertCount_fifth_eq_thirty_two_mul_iff
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (twoArmCertCount r S L) ^ 5) = 32 * (J + 1) ↔
      max A B = 0 := by
  rw [sum_twoArmCertCount_fifth_le hr hJ hJS hA hB]
  omega

/-- The deficit-fourth-power sum over `L ≤ J` is zero iff both
earliest arm clocks are `0` (clock `0` is in the horizon). -/
theorem sum_two_sub_twoArmCertCount_fourth_eq_zero_iff
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (2 - twoArmCertCount r S L) ^ 4) = 0 ↔
      max A B = 0 := by
  rw [sum_two_sub_twoArmCertCount_fourth_le hr hJ hJS hA hB,
    card_count_eq_zero_le hr hJ hJS hA hB,
    card_count_eq_one_le hr hJ hJS hA hB]
  omega

/-- Source parameterization: from a both clock within the
arm bounds, there are earliest arm clocks `A B ≤ J` whose
truncated contributions give the fifth-power sum over
`L ≤ J`. -/
theorem exists_arm_clock_count_fifth_sum_param
    {low t S J : ℕ}
    (hJ : J ≤ min 48 (11 + S))
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ A B, A ≤ J ∧ B ≤ J ∧
      (∑ L ∈ Finset.range (J + 1),
        (twoArmCertCount
          (230 + 256 * low + 65536 * t) S L) ^ 5) =
        (J + 1 - A) + (J + 1 - B) +
          30 * (J + 1 - max A B) := by
  obtain ⟨A, ⟨hAJ, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBJ, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  have hJ48 : J ≤ 48 := le_trans hJ (min_le_left 48 (11 + S))
  have hJS : J ≤ 11 + S :=
    le_trans hJ (min_le_right 48 (11 + S))
  refine ⟨A, B, hAJ, hBJ, ?_⟩
  rw [sum_twoArmCertCount_fifth_le (by omega) hJ48 hJS
    ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩]
  have hAmin : min (J + 1) A = A := by omega
  have hBmin : min (J + 1) B = B := by omega
  have hMmin : min (J + 1) (max A B) = max A B := by omega
  rw [hAmin, hBmin, hMmin]

end B17SlopeTests

#print axioms B17SlopeTests.twoArmCertCount_fifth_eq
#print axioms B17SlopeTests.two_sub_twoArmCertCount_fourth_eq
#print axioms B17SlopeTests.sum_twoArmCertCount_fifth_le
#print axioms
  B17SlopeTests.sum_twoArmCertCount_fifth_eq_card_one_add_thirty_two_card_two
#print axioms B17SlopeTests.sum_two_sub_twoArmCertCount_fourth_le
#print axioms B17SlopeTests.sum_fourth_le_sum_fifth_le_two_mul_sum_fourth
#print axioms B17SlopeTests.sum_twoArmCertCount_fifth_eq_zero_iff
#print axioms B17SlopeTests.sum_twoArmCertCount_fifth_pos_iff
#print axioms
  B17SlopeTests.sum_twoArmCertCount_fifth_eq_thirty_two_mul_iff
#print axioms
  B17SlopeTests.sum_two_sub_twoArmCertCount_fourth_eq_zero_iff
#print axioms
  B17SlopeTests.exists_arm_clock_count_fifth_sum_param
