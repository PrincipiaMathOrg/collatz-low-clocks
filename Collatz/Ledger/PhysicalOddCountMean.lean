import Collatz.Ledger.PhysicalOddCountCriterion

/-! # A conditional Collatz criterion from the mean physical odd count -/

namespace CollatzConjecture

open Filter Finset Function
open scoped Classical Topology

/-- Mean odd-input count among the actual starts from `1` through `Y`. -/
noncomputable def physicalOddCountMean (m Y : ℕ) : ℝ :=
  (∑ j ∈ range Y, (shortcutOddCount m (j + 1) : ℝ)) / (Y : ℝ)

private theorem sum_positive_start_indicator (Y : ℕ) (P : ℕ → Prop) :
    (∑ j ∈ range Y, if P (j + 1) then (1 : ℝ) else 0) =
      (((range Y).filter (fun j => P (j + 1))).card : ℝ) := by
  rw [← sum_filter]
  simp

/-- Decompose the mean by the physical parity of the input at each clock. -/
theorem physicalOddCountMean_eq_sum_odd_input_fractions (m Y : ℕ) :
    physicalOddCountMean m Y =
      ∑ t ∈ range m, positiveStartsFraction (fun n => Odd (shortcutStep^[t] n)) Y := by
  have hc (t n : ℕ) : (shortcutOddCount t n : ℝ) =
      ∑ j ∈ range t, @ite ℝ (Odd (shortcutStep^[j] n)) (Classical.propDecidable _) 1 0 := by
    induction t with
    | zero => simp [shortcutOddCount]
    | succ t ih =>
      rw [shortcutOddCount_add, Nat.cast_add, ih, sum_range_succ]
      by_cases he : Even (shortcutStep^[t] n)
      · simp [shortcutOddCount, he, Nat.not_odd_iff_even.mpr he]
      · simp [shortcutOddCount, he, Nat.not_even_iff_odd.mp he]
  unfold physicalOddCountMean positiveStartsFraction
  rw [← sum_div]
  congr 1
  simp only [hc, sum_comm (s := range Y) (t := range m)]
  apply sum_congr rfl
  intro t _
  convert! sum_positive_start_indicator Y (fun n => Odd (shortcutStep^[t] n)) using 1
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext j
  simp only [mem_filter]

/-- The high tail spends the mean in excess of the lower threshold. The
low tail accounts for starts that contribute less than that threshold. -/
theorem physicalOddCount_tail_gap_le_mean {m Y : ℕ} (hY : 0 < Y) {lower upper : ℝ}
    (hlu : lower ≤ upper) :
    (upper - lower) * positiveStartsFraction (fun n => upper ≤ shortcutOddCount m n) Y ≤
      physicalOddCountMean m Y - lower +
        lower * positiveStartsFraction (fun n => (shortcutOddCount m n : ℝ) < lower) Y := by
  let K := fun j : ℕ => (shortcutOddCount m (j + 1) : ℝ)
  have hpt (j : ℕ) :
      (upper - lower) * (if upper ≤ K j then (1 : ℝ) else 0) + lower -
        lower * (if K j < lower then (1 : ℝ) else 0) ≤ K j := by
    by_cases hhigh : upper ≤ K j
    · have hnot : ¬ K j < lower := not_lt_of_ge (hlu.trans hhigh)
      simp [hhigh, hnot]
    · by_cases hlow : K j < lower
      · have hnonneg : 0 ≤ K j := Nat.cast_nonneg _
        simpa [hhigh, hlow] using hnonneg
      · simpa [hhigh, hlow] using le_of_not_gt hlow
  have hs := sum_le_sum (s := range Y) (fun j _ => hpt j)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hs
  rw [mul_comm (Y : ℝ) lower] at hs
  rw [sum_positive_start_indicator Y (fun n => upper ≤ (shortcutOddCount m n : ℝ)),
    sum_positive_start_indicator Y (fun n => (shortcutOddCount m n : ℝ) < lower)] at hs
  have hyR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hdiv := div_le_div_of_nonneg_right hs hyR.le
  unfold physicalOddCountMean positiveStartsFraction
  simp only [sub_div, add_div, mul_div_assoc, div_self hyR.ne', mul_one] at hdiv
  linarith only [hdiv]

/-- At a positive clock, a near-half mean and a small lower tail bound the
physical 52 percent upper tail. -/
theorem physicalOddCount_tail_le_of_mean_lowerTail {m Y : ℕ} (hm : 0 < m) (hY : 0 < Y)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hmean : physicalOddCountMean m Y ≤ (1 / 2 + ε) * (m : ℝ))
    (hlow : positiveStartsFraction (fun n => (shortcutOddCount m n : ℝ) <
      (1 / 2 - ε) * (m : ℝ)) Y ≤ δ) :
    positiveStartsFraction (fun n => (13 / 25 : ℝ) * (m : ℝ) ≤ shortcutOddCount m n) Y ≤
      100 * ε + 25 * δ := by
  let lower := (1 / 2 - ε) * (m : ℝ)
  let upper := (13 / 25 : ℝ) * (m : ℝ)
  let p := positiveStartsFraction (fun n => upper ≤ shortcutOddCount m n) Y
  let q := positiveStartsFraction (fun n => (shortcutOddCount m n : ℝ) < lower) Y
  change p ≤ 100 * ε + 25 * δ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 ≤ p := by unfold p positiveStartsFraction; positivity
  have hlu : lower ≤ upper := mul_le_mul_of_nonneg_right (by linarith) hmR.le
  have hgap := physicalOddCount_tail_gap_le_mean (m := m) hY hlu
  change (upper - lower) * p ≤ physicalOddCountMean m Y - lower + lower * q at hgap
  have hL0 : 0 ≤ lower := mul_nonneg (sub_nonneg.mpr hεhalf) hmR.le
  have hLhalf : lower ≤ (m : ℝ) / 2 := by
    dsimp [lower]
    nlinarith only [mul_nonneg hε hmR.le]
  have hlow_d : lower * q ≤ ((m : ℝ) / 2) * δ :=
    (mul_le_mul_of_nonneg_left hlow hL0).trans (mul_le_mul_of_nonneg_right hLhalf hδ)
  have hdiff : (1 / 50 : ℝ) * (m : ℝ) ≤ upper - lower := by
    dsimp [upper, lower]
    nlinarith only [mul_nonneg hε hmR.le]
  have hle := mul_le_mul_of_nonneg_right hdiff hp
  have hmeanlow : physicalOddCountMean m Y - lower ≤ 2 * ε * (m : ℝ) := by
    dsimp [lower]
    nlinarith only [hmean]
  have hcombined := (hle.trans hgap).trans (add_le_add hmeanlow hlow_d)
  have hscale : (m : ℝ) * (p / 50) ≤ (m : ℝ) * (2 * ε + δ / 2) := by
    nlinarith only [hcombined]
  linarith only [le_of_mul_le_mul_left hscale hmR]

/-- At six times the source bit length, an eventual lower-tail estimate
and a cofinal upper mean approaching one half suffice for Collatz. -/
theorem collatz_of_cofinal_physical_oddCount_mean
    (hLow : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop,
      positiveStartsFraction (fun n => (shortcutOddCount (6 * Y.log2) n : ℝ) <
        (1 / 2 - ε) * (6 * Y.log2 : ℕ)) Y ≤ δ)
    (hMean : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ Y ≥ N₀,
      physicalOddCountMean (6 * Y.log2) Y ≤ (1 / 2 + ε) * (6 * Y.log2 : ℕ))
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 := by
  apply collatz_of_cofinally_small_physical_oddCount_tail _ n hn
  intro δ hδ N₀
  let ε := min (δ / 250) (1 / 4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεhalf : ε ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hLow ε hε ε hε)
  obtain ⟨Y, hY, hmean⟩ := hMean ε hε (max N₀ (max A 2))
  have hYA : A ≤ Y := (le_max_left A 2).trans ((le_max_right N₀ _).trans hY)
  have hYtwo : 2 ≤ Y := (le_max_right A 2).trans ((le_max_right N₀ _).trans hY)
  have hYpos : 0 < Y := by omega
  have hlog : 1 ≤ Y.log2 := (Nat.le_log2 hYpos.ne').2 (by simpa using hYtwo)
  have hm : 0 < 6 * Y.log2 := by omega
  have htail := physicalOddCount_tail_le_of_mean_lowerTail hm hYpos hε.le hεhalf hε.le hmean (hA Y hYA)
  have hεD : ε ≤ δ / 250 := min_le_left _ _
  exact ⟨Y, (le_max_left N₀ _).trans hY, htail.trans_lt (by linarith only [hεD, hδ])⟩

end CollatzConjecture
