import Mathlib

namespace ExcessBucketArithmetic

/-- Exact rational form of the stated half-bucket weight sum `0.00594183`. -/
def weightSum : ℚ := 594183 / 100000000

/-- Exact rational form of the stated extra-interval lower endpoint. -/
def extraLo : ℚ := 619307 / 100000000

/-- Exact rational form of the stated extra-interval upper endpoint. -/
def extraHi : ℚ := 628297 / 100000000

theorem constants_ordered : weightSum < extraLo ∧ extraLo < extraHi := by
  constructor <;> norm_num [weightSum, extraLo, extraHi]

theorem extra_width : extraHi - extraLo = 899 / 10000000 := by
  norm_num [extraLo, extraHi]

theorem extraLo_gap : extraLo - weightSum = 6281 / 25000000 := by
  norm_num [weightSum, extraLo]

theorem extraHi_gap : extraHi - weightSum = 17057 / 50000000 := by
  norm_num [weightSum, extraHi]

/-- If nonnegative half-bucket weights have the stated total, every individual
weight is bounded by that total, hence lies strictly below the extra interval.
The identification of a concrete table with these weights is an input. -/
theorem weight_lt_extraLo {n : ℕ} (w : Fin n → ℚ)
    (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j, w j = weightSum) (j : Fin n) :
    w j < extraLo := by
  have hle : w j ≤ ∑ i, w i :=
    Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ j)
  rw [hsum] at hle
  have hlt := constants_ordered.1
  linarith

/-- The threshold expression in the part, normalized by `s + 4`. -/
theorem threshold_normalize (alpha Delta : ℚ) (s : ℕ) :
    (alpha * (s + 4) - Delta - 1) / (s + 4)
      = alpha - (Delta + 1) / (s + 4) := by
  have hs : ((s : ℚ) + 4) ≠ 0 := by positivity
  field_simp
  ring

/-- Ratio threshold test without division: for `p > 0`, the ratio `q / p`
passes the normalized `Bin(s)` threshold exactly when the cross-multiplied
inequality holds.  Here `q` and `p` abstract `q'_s` and `p'_s`. -/
theorem ratio_threshold_iff {q p alpha Delta : ℚ} {s : ℕ} (hp : 0 < p) :
    (alpha * (s + 4) - Delta - 1) / (s + 4) ≤ q / p ↔
      p * (alpha * (s + 4) - Delta - 1) ≤ q * (s + 4) := by
  have hs : (0 : ℚ) < s + 4 := by positivity
  constructor
  · intro h
    have h1 := (div_le_div_iff₀ hs hp).mp h
    linarith [h1]
  · intro h
    apply (div_le_div_iff₀ hs hp).mpr
    linarith [h]

/-- Finite `S_lo`/`S_up` table comparison over the stated range `h < 20`:
pointwise lower/upper table entries give ordered totals.  Concrete table
values and their identification with receiver classes are explicit inputs. -/
theorem table_totals_ordered (Slo Sup : Fin 20 → ℚ)
    (h : ∀ i, Slo i ≤ Sup i) :
    ∑ i, Slo i ≤ ∑ i, Sup i :=
  Finset.sum_le_sum fun i _ => h i

/-- If the lower table total already reaches the extra interval and the upper
table total does not exceed its top, both totals lie in the interval. -/
theorem table_totals_in_extra (Slo Sup : Fin 20 → ℚ)
    (h : ∀ i, Slo i ≤ Sup i)
    (hlo : extraLo ≤ ∑ i, Slo i)
    (hhi : ∑ i, Sup i ≤ extraHi) :
    extraLo ≤ ∑ i, Slo i ∧ ∑ i, Slo i ≤ extraHi ∧
      extraLo ≤ ∑ i, Sup i ∧ ∑ i, Sup i ≤ extraHi := by
  have hord := table_totals_ordered Slo Sup h
  exact ⟨hlo, le_trans hord hhi, le_trans hlo hord, hhi⟩

/-- Membership in the stated extra interval, in exact rational form. -/
theorem mem_extra_iff {x : ℚ} :
    x ∈ Set.Icc extraLo extraHi ↔
      619307 / 100000000 ≤ x ∧ x ≤ 628297 / 100000000 := by
  simp [extraLo, extraHi]

end ExcessBucketArithmetic
