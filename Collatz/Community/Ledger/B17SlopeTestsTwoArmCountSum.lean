import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmCountDuration

/-!
# B17 slope tests: sum of certifying-arm counts over clocks

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  If `A` and `B` are the earliest arm-1 and
arm-2 certification clocks, then at each clock `L` within the
arm bounds the certifying-arm count is the sum of the two
indicators `A ≤ L` and `B ≤ L`.  Hence the sum of the counts
over `L ≤ J` (under `J ≤ 48`, `J ≤ 11 + S`) is the sum of the
two truncated arm contributions
`(J + 1 - min (J + 1) A) + (J + 1 - min (J + 1) B)`, the
complementary sum is `min (J + 1) A + min (J + 1) B`, and the
sum is zero / positive / maximal exactly according as
`J < min A B`, `min A B ≤ J`, or `max A B = 0`.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Pointwise: the count is the sum of the two earliest-arm
clock indicators, under the arm hypotheses. -/
theorem twoArmCertCount_eq_indicator_add
    {r S A B L : ℕ} (hr : 230 ≤ r) (hL : L ≤ 48)
    (hLS : L ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    twoArmCertCount r S L =
      (if A ≤ L then 1 else 0) +
        (if B ≤ L then 1 else 0) := by
  by_cases hAL : A ≤ L <;> by_cases hBL : B ≤ L
  · rw [(twoArmCertCount_eq_two_iff_max_arm_clocks_le
      hr hL hLS hA hB).mpr (by omega)]
    simp [hAL, hBL]
  · rw [(twoArmCertCount_eq_one_iff_between_arm_clocks
      hr hL hLS hA hB).mpr ⟨by omega, by omega⟩]
    simp [hAL, hBL]
  · rw [(twoArmCertCount_eq_one_iff_between_arm_clocks
      hr hL hLS hA hB).mpr ⟨by omega, by omega⟩]
    simp [hAL, hBL]
  · rw [(twoArmCertCount_eq_zero_iff_lt_min_arm_clocks
      hr hL hLS hA hB).mpr (by omega)]
    simp [hAL, hBL]

/-- Sum of one earliest-arm clock indicator over `L ≤ J`. -/
theorem sum_indicator_le_range (A J : ℕ) :
    (∑ L ∈ Finset.range (J + 1),
      (if A ≤ L then 1 else 0)) =
      J + 1 - min (J + 1) A := by
  rw [Finset.sum_boole]
  have hset : Finset.filter (fun L => A ≤ L)
        (Finset.range (J + 1)) =
      Finset.Ico (min (J + 1) A) (J + 1) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico]
    omega
  rw [hset, Nat.card_Ico]
  simp

/-- Sum of the certifying-arm counts over `L ≤ J` is the
sum of the two truncated arm contributions. -/
theorem sum_twoArmCertCount_le
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1), twoArmCertCount r S L) =
      (J + 1 - min (J + 1) A) +
        (J + 1 - min (J + 1) B) := by
  have hcong : (∑ L ∈ Finset.range (J + 1),
        twoArmCertCount r S L) =
      ∑ L ∈ Finset.range (J + 1),
        ((if A ≤ L then 1 else 0) +
          (if B ≤ L then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro L hL
    rw [Finset.mem_range] at hL
    exact twoArmCertCount_eq_indicator_add hr
      (by omega) (by omega) hA hB
  rw [hcong, Finset.sum_add_distrib,
    sum_indicator_le_range, sum_indicator_le_range]

/-- The count sum is the number of count-`1` clocks plus
twice the number of count-`2` clocks. -/
theorem sum_twoArmCertCount_eq_card_one_add_two_card_two
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1), twoArmCertCount r S L) =
      (Finset.filter (fun L => twoArmCertCount r S L = 1)
          (Finset.range (J + 1))).card +
        2 * (Finset.filter
          (fun L => twoArmCertCount r S L = 2)
          (Finset.range (J + 1))).card := by
  rw [sum_twoArmCertCount_le hr hJ hJS hA hB,
    card_count_eq_one_le hr hJ hJS hA hB,
    card_count_eq_two_le hr hJ hJS hA hB]
  omega

/-- Complementary sum: the total shortfall from two
certifying arms over `L ≤ J`. -/
theorem sum_two_sub_twoArmCertCount_le
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (2 - twoArmCertCount r S L)) =
      min (J + 1) A + min (J + 1) B := by
  have htotal :
      (∑ L ∈ Finset.range (J + 1),
          (2 - twoArmCertCount r S L)) +
        (∑ L ∈ Finset.range (J + 1),
          twoArmCertCount r S L) =
        2 * (J + 1) := by
    rw [← Finset.sum_add_distrib]
    have hcong : (∑ L ∈ Finset.range (J + 1),
          ((2 - twoArmCertCount r S L) +
            twoArmCertCount r S L)) =
        ∑ _L ∈ Finset.range (J + 1), 2 := by
      apply Finset.sum_congr rfl
      intro L _hL
      have hle := twoArmCertCount_le_two r S L
      omega
    rw [hcong, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    ring
  rw [sum_twoArmCertCount_le hr hJ hJS hA hB] at htotal
  omega

/-- The count sum over `L ≤ J` is zero iff `J` is before
the earlier earliest arm clock. -/
theorem sum_twoArmCertCount_eq_zero_iff
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      twoArmCertCount r S L) = 0 ↔
      J < min A B := by
  rw [sum_twoArmCertCount_le hr hJ hJS hA hB]
  omega

/-- The count sum over `L ≤ J` is positive iff the earlier
earliest arm clock is at or before `J`. -/
theorem sum_twoArmCertCount_pos_iff
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    0 < (∑ L ∈ Finset.range (J + 1),
      twoArmCertCount r S L) ↔
      min A B ≤ J := by
  rw [sum_twoArmCertCount_le hr hJ hJS hA hB]
  omega

/-- The count sum over `L ≤ J` is maximal, `2 * (J + 1)`,
iff both earliest arm clocks are `0`. -/
theorem sum_twoArmCertCount_eq_two_mul_iff
    {r S A B J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      twoArmCertCount r S L) = 2 * (J + 1) ↔
      max A B = 0 := by
  rw [sum_twoArmCertCount_le hr hJ hJS hA hB]
  omega

/-- Source parameterization: from a both clock within the
arm bounds, there are earliest arm clocks `A B ≤ J` whose
truncated contributions give the count sum over `L ≤ J`. -/
theorem exists_arm_clock_count_sum_param
    {low t S J : ℕ}
    (hJ : J ≤ min 48 (11 + S))
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ A B, A ≤ J ∧ B ≤ J ∧
      (∑ L ∈ Finset.range (J + 1),
        twoArmCertCount
          (230 + 256 * low + 65536 * t) S L) =
        (J + 1 - A) + (J + 1 - B) := by
  obtain ⟨A, ⟨hAJ, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBJ, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  have hJ48 : J ≤ 48 := le_trans hJ (min_le_left 48 (11 + S))
  have hJS : J ≤ 11 + S :=
    le_trans hJ (min_le_right 48 (11 + S))
  refine ⟨A, B, hAJ, hBJ, ?_⟩
  rw [sum_twoArmCertCount_le (by omega) hJ48 hJS
    ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩]
  have hAmin : min (J + 1) A = A := by omega
  have hBmin : min (J + 1) B = B := by omega
  rw [hAmin, hBmin]

end B17SlopeTests

#print axioms B17SlopeTests.twoArmCertCount_eq_indicator_add
#print axioms B17SlopeTests.sum_indicator_le_range
#print axioms B17SlopeTests.sum_twoArmCertCount_le
#print axioms
  B17SlopeTests.sum_twoArmCertCount_eq_card_one_add_two_card_two
#print axioms B17SlopeTests.sum_two_sub_twoArmCertCount_le
#print axioms B17SlopeTests.sum_twoArmCertCount_eq_zero_iff
#print axioms B17SlopeTests.sum_twoArmCertCount_pos_iff
#print axioms B17SlopeTests.sum_twoArmCertCount_eq_two_mul_iff
#print axioms B17SlopeTests.exists_arm_clock_count_sum_param
