import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsTwoArmCountSeventh

/-!
# B17 slope tests: uniform power of the certifying-arm count

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and n-7ec91daf1c.  This closes the fixed-moment family
uniformly: for every exponent `p ≥ 1`, if `A` and `B` are the
earliest arm-1 and arm-2 certification clocks, then pointwise
the `p`-th power of the certifying-arm count is the sum of the
two arm indicators plus `(2^p - 2)` times the both-arm
indicator, and `(2 - count)^p` is `2^p` times the neither
indicator plus the exactly-one indicator.  Summing over
`L ≤ J` (under `J ≤ 48`, `J ≤ 11 + S`) gives closed forms in
the truncated arm contributions and the phase cardinalities,
the `p` / `p + 1` moment comparison, and the zero / positive /
deficit-zero characterizations, all uniformly in `p`.

Identification with the source program's own `arm_category`
/ `c1 ≤ 3` bookkeeping is NOT established here (see the
audit warning in n-ffe16efc06); nor is the MarkedRows i=16
composition.
-/

namespace B17SlopeTests

/-- Pointwise `p`-th power, uniformly for `p ≥ 1`: arm
indicators plus `(2^p - 2)` times the both-arm indicator. -/
theorem twoArmCertCount_pow_eq
    {r S A B L p : ℕ} (hp : 1 ≤ p) (hr : 230 ≤ r)
    (hL : L ≤ 48) (hLS : L ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (twoArmCertCount r S L) ^ p =
      (if A ≤ L then 1 else 0) +
        (if B ≤ L then 1 else 0) +
        (2 ^ p - 2) * (if max A B ≤ L then 1 else 0) := by
  obtain ⟨k, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hpos : 0 < 2 ^ k := by positivity
  have hq : 2 ≤ 2 ^ (k + 1) := by
    rw [pow_succ]
    omega
  rw [twoArmCertCount_eq_indicator_add hr hL hLS hA hB]
  by_cases hAL : A ≤ L <;> by_cases hBL : B ≤ L <;>
    simp [hAL, hBL] <;> omega

/-- Pointwise deficit `p`-th power, uniformly for `p ≥ 1`:
`2^p` times the neither indicator plus the exactly-one
indicator. -/
theorem two_sub_twoArmCertCount_pow_eq
    {r S A B L p : ℕ} (hp : 1 ≤ p) (hr : 230 ≤ r)
    (hL : L ≤ 48) (hLS : L ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (2 - twoArmCertCount r S L) ^ p =
      2 ^ p * (if L < min A B then 1 else 0) +
        (if min A B ≤ L ∧ L < max A B then 1 else 0) := by
  obtain ⟨k, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [twoArmCertCount_eq_indicator_add hr hL hLS hA hB]
  by_cases hAL : A ≤ L <;> by_cases hBL : B ≤ L <;>
    simp [hAL, hBL, lt_min_iff, min_le_iff, lt_max_iff,
      ← not_le]

/-- Sum of `p`-th powers of counts over `L ≤ J`, uniformly
for `p ≥ 1`. -/
theorem sum_twoArmCertCount_pow_le
    {r S A B J p : ℕ} (hp : 1 ≤ p) (hr : 230 ≤ r)
    (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (twoArmCertCount r S L) ^ p) =
      (J + 1 - min (J + 1) A) +
        (J + 1 - min (J + 1) B) +
        (2 ^ p - 2) * (J + 1 - min (J + 1) (max A B)) := by
  have hcong : (∑ L ∈ Finset.range (J + 1),
        (twoArmCertCount r S L) ^ p) =
      ∑ L ∈ Finset.range (J + 1),
        ((if A ≤ L then 1 else 0) +
          (if B ≤ L then 1 else 0) +
          (2 ^ p - 2) * (if max A B ≤ L then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro L hL
    rw [Finset.mem_range] at hL
    exact twoArmCertCount_pow_eq hp hr (by omega) (by omega)
      hA hB
  rw [hcong, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_indicator_le_range,
    sum_indicator_le_range, sum_indicator_le_range]

/-- The `p`-th-power sum is the count-`1` cardinality plus
`2^p` times the count-`2` cardinality, uniformly for
`p ≥ 1`. -/
theorem sum_twoArmCertCount_pow_eq_card_one_add_two_pow_card_two
    {r S A B J p : ℕ} (hp : 1 ≤ p) (hr : 230 ≤ r)
    (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (twoArmCertCount r S L) ^ p) =
      (Finset.filter (fun L => twoArmCertCount r S L = 1)
          (Finset.range (J + 1))).card +
        2 ^ p * (Finset.filter
          (fun L => twoArmCertCount r S L = 2)
          (Finset.range (J + 1))).card := by
  have hp0 : p ≠ 0 := by omega
  have hcong : (∑ L ∈ Finset.range (J + 1),
        (twoArmCertCount r S L) ^ p) =
      ∑ L ∈ Finset.range (J + 1),
        ((if twoArmCertCount r S L = 1 then 1 else 0) +
          2 ^ p * (if twoArmCertCount r S L = 2 then 1
            else 0)) := by
    apply Finset.sum_congr rfl
    intro L _hL
    have hle := twoArmCertCount_le_two r S L
    by_cases h0 : twoArmCertCount r S L = 0
    · simp [h0, hp0]
    · by_cases h1 : twoArmCertCount r S L = 1
      · simp [h0, h1]
      · have h2 : twoArmCertCount r S L = 2 := by omega
        simp [h0, h1, h2]
  rw [hcong, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]
  simp

/-- The deficit-`p`-th-power sum is `2^p` times the
count-`0` cardinality plus the count-`1` cardinality,
uniformly for `p ≥ 1`. -/
theorem sum_two_sub_twoArmCertCount_pow_le
    {r S A B J p : ℕ} (hp : 1 ≤ p) (hr : 230 ≤ r)
    (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (2 - twoArmCertCount r S L) ^ p) =
      2 ^ p * (Finset.filter
          (fun L => twoArmCertCount r S L = 0)
          (Finset.range (J + 1))).card +
        (Finset.filter (fun L => twoArmCertCount r S L = 1)
          (Finset.range (J + 1))).card := by
  have hp0 : p ≠ 0 := by omega
  have hcong : (∑ L ∈ Finset.range (J + 1),
        (2 - twoArmCertCount r S L) ^ p) =
      ∑ L ∈ Finset.range (J + 1),
        (2 ^ p * (if twoArmCertCount r S L = 0 then 1
            else 0) +
          (if twoArmCertCount r S L = 1 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro L _hL
    have hle := twoArmCertCount_le_two r S L
    by_cases h0 : twoArmCertCount r S L = 0
    · simp [h0]
    · by_cases h1 : twoArmCertCount r S L = 1
      · simp [h0, h1, hp0]
      · have h2 : twoArmCertCount r S L = 2 := by omega
        simp [h0, h1, h2, hp0]
  rw [hcong, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]
  simp

/-- `p` / `p + 1` moment comparison over `L ≤ J`, uniformly
for `p ≥ 1`. -/
theorem sum_pow_le_sum_pow_succ_le_two_mul_sum_pow
    {r S A B J p : ℕ} (hp : 1 ≤ p) (hr : 230 ≤ r)
    (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
        (twoArmCertCount r S L) ^ p) ≤
        (∑ L ∈ Finset.range (J + 1),
          (twoArmCertCount r S L) ^ (p + 1)) ∧
      (∑ L ∈ Finset.range (J + 1),
          (twoArmCertCount r S L) ^ (p + 1)) ≤
        2 * (∑ L ∈ Finset.range (J + 1),
          (twoArmCertCount r S L) ^ p) := by
  rw [sum_twoArmCertCount_pow_eq_card_one_add_two_pow_card_two
      hp hr hJ hJS hA hB,
    sum_twoArmCertCount_pow_eq_card_one_add_two_pow_card_two
      (by omega) hr hJ hJS hA hB]
  have hsucc : 2 ^ (p + 1) *
        (Finset.filter (fun L => twoArmCertCount r S L = 2)
          (Finset.range (J + 1))).card =
      2 * (2 ^ p *
        (Finset.filter (fun L => twoArmCertCount r S L = 2)
          (Finset.range (J + 1))).card) := by
    rw [pow_succ']
    ring
  rw [hsucc]
  constructor <;> omega

/-- The `p`-th-power sum over `L ≤ J` is zero iff `J` is
before the earlier earliest arm clock, uniformly for
`p ≥ 1`. -/
theorem sum_twoArmCertCount_pow_eq_zero_iff
    {r S A B J p : ℕ} (hp : 1 ≤ p) (hr : 230 ≤ r)
    (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (twoArmCertCount r S L) ^ p) = 0 ↔
      J < min A B := by
  rw [sum_twoArmCertCount_pow_le hp hr hJ hJS hA hB]
  constructor
  · intro h
    have h1 := (add_eq_zero.mp h).1
    have hx := (add_eq_zero.mp h1).1
    have hy := (add_eq_zero.mp h1).2
    omega
  · intro h
    have hx : J + 1 - min (J + 1) A = 0 := by omega
    have hy : J + 1 - min (J + 1) B = 0 := by omega
    have hz : J + 1 - min (J + 1) (max A B) = 0 := by omega
    simp [hx, hy, hz]

/-- The `p`-th-power sum over `L ≤ J` is positive iff the
earlier earliest arm clock is at or before `J`, uniformly
for `p ≥ 1`. -/
theorem sum_twoArmCertCount_pow_pos_iff
    {r S A B J p : ℕ} (hp : 1 ≤ p) (hr : 230 ≤ r)
    (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    0 < (∑ L ∈ Finset.range (J + 1),
      (twoArmCertCount r S L) ^ p) ↔
      min A B ≤ J := by
  have hz := sum_twoArmCertCount_pow_eq_zero_iff hp hr hJ
    hJS hA hB
  omega

/-- The deficit-`p`-th-power sum over `L ≤ J` is zero iff
both earliest arm clocks are `0`, uniformly for `p ≥ 1`. -/
theorem sum_two_sub_twoArmCertCount_pow_eq_zero_iff
    {r S A B J p : ℕ} (hp : 1 ≤ p) (hr : 230 ≤ r)
    (hJ : J ≤ 48) (hJS : J ≤ 11 + S)
    (hA : Arm1CertThrough r A ∧
      ∀ K, K < A → ¬ Arm1CertThrough r K)
    (hB : Arm2CertThrough r B ∧
      ∀ K, K < B → ¬ Arm2CertThrough r K) :
    (∑ L ∈ Finset.range (J + 1),
      (2 - twoArmCertCount r S L) ^ p) = 0 ↔
      max A B = 0 := by
  rw [sum_two_sub_twoArmCertCount_pow_le hp hr hJ hJS hA hB,
    card_count_eq_zero_le hr hJ hJS hA hB,
    card_count_eq_one_le hr hJ hJS hA hB]
  constructor
  · intro h
    have hq : (2 : ℕ) ^ p ≠ 0 := by positivity
    have h1 := (add_eq_zero.mp h).1
    have h0 : min (J + 1) (min A B) = 0 :=
      (Nat.mul_eq_zero.mp h1).resolve_left hq
    have h2 := (add_eq_zero.mp h).2
    omega
  · intro h
    have hmin : min A B = 0 := by omega
    simp [h, hmin]

/-- Source parameterization: from a both clock within the
arm bounds, there are earliest arm clocks `A B ≤ J` whose
truncated contributions give the `p`-th-power sum over
`L ≤ J`, uniformly for `p ≥ 1`. -/
theorem exists_arm_clock_count_pow_sum_param
    {low t S J p : ℕ} (hp : 1 ≤ p)
    (hJ : J ≤ min 48 (11 + S))
    (h : BothCertThrough (230 + 256 * low + 65536 * t) J) :
    ∃ A B, A ≤ J ∧ B ≤ J ∧
      (∑ L ∈ Finset.range (J + 1),
        (twoArmCertCount
          (230 + 256 * low + 65536 * t) S L) ^ p) =
        (J + 1 - A) + (J + 1 - B) +
          (2 ^ p - 2) * (J + 1 - max A B) := by
  obtain ⟨A, ⟨hAJ, hA, hAbefore⟩, -⟩ :=
    exists_unique_earliest_arm1_clock h.1
  obtain ⟨B, ⟨hBJ, hB, hBbefore⟩, -⟩ :=
    exists_unique_earliest_arm2_clock h.2
  have hJ48 : J ≤ 48 := le_trans hJ (min_le_left 48 (11 + S))
  have hJS : J ≤ 11 + S :=
    le_trans hJ (min_le_right 48 (11 + S))
  refine ⟨A, B, hAJ, hBJ, ?_⟩
  rw [sum_twoArmCertCount_pow_le hp (by omega) hJ48 hJS
    ⟨hA, hAbefore⟩ ⟨hB, hBbefore⟩]
  have hAmin : min (J + 1) A = A := by omega
  have hBmin : min (J + 1) B = B := by omega
  have hMmin : min (J + 1) (max A B) = max A B := by omega
  rw [hAmin, hBmin, hMmin]

end B17SlopeTests

#print axioms B17SlopeTests.twoArmCertCount_pow_eq
#print axioms B17SlopeTests.two_sub_twoArmCertCount_pow_eq
#print axioms B17SlopeTests.sum_twoArmCertCount_pow_le
#print axioms
  B17SlopeTests.sum_twoArmCertCount_pow_eq_card_one_add_two_pow_card_two
#print axioms B17SlopeTests.sum_two_sub_twoArmCertCount_pow_le
#print axioms
  B17SlopeTests.sum_pow_le_sum_pow_succ_le_two_mul_sum_pow
#print axioms B17SlopeTests.sum_twoArmCertCount_pow_eq_zero_iff
#print axioms B17SlopeTests.sum_twoArmCertCount_pow_pos_iff
#print axioms
  B17SlopeTests.sum_two_sub_twoArmCertCount_pow_eq_zero_iff
#print axioms
  B17SlopeTests.exists_arm_clock_count_pow_sum_param
