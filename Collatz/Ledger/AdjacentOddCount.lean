import Collatz.Ledger.AllOddExitSwitch
import Collatz.Ledger.ShortcutDrift

/-! # The odd-count gap between bounded and escaping shortcut orbits -/

namespace CollatzConjecture

open Filter Function

private theorem parityDrift_eq_oddCount (k n : ℕ) :
    shortcutParityDrift k n =
      (shortcutOddCount k n : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 := by
  simp [shortcutParityDrift, shortcutSlope_eq_three_pow, Real.log_pow]

private theorem correctionSum_ge_oddCount_mul {n B : ℕ} (hn : 0 < n)
    (hB : ∀ j : ℕ, shortcutStep^[j] n ≤ B) (k : ℕ) :
    (shortcutOddCount k n : ℝ) * Real.log (1 + 1 / (3 * (B : ℝ))) ≤
      ∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n) := by
  induction k generalizing n with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have hs : 0 < shortcutStep n := by
      obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate 1 n
      have hs₁ : 0 < shortcutStep^[1] n := hi ▸ iterate_collatzStep_pos hn i
      simpa using hs₁
    have hBs (j : ℕ) : shortcutStep^[j] (shortcutStep n) ≤ B := by
      rw [← iterate_succ_apply]
      exact hB (j + 1)
    have hind := ih hs hBs
    rw [Finset.sum_range_succ', shortcutOddCount]
    simp only [iterate_zero_apply, iterate_succ_apply, Nat.cast_add]
    by_cases he : Even n
    · simpa [he, shortcutLogCorrection] using hind
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hnB : n ≤ B := by simpa using hB 0
      have hnBR : (n : ℝ) ≤ B := by exact_mod_cast hnB
      have hrecip := one_div_le_one_div_of_le (show 0 < 3 * (n : ℝ) by positivity)
        (show 3 * (n : ℝ) ≤ 3 * (B : ℝ) by linarith)
      have hlog := Real.log_le_log
        (show 0 < 1 + 1 / (3 * (B : ℝ)) by positivity) (add_le_add (le_refl 1) hrecip)
      simp only [ite_eq_right he, Nat.cast_one, add_mul, one_mul]
      rw [show shortcutLogCorrection n = Real.log (1 + 1 / (3 * (n : ℝ))) by
        simp [shortcutLogCorrection, he]]
      exact add_le_add hind hlog

/-- A height bound gives an odd-count upper bound with a coefficient strictly
larger than `log 3`, because each odd input has a positive log correction. -/
theorem shortcutOddCount_upper_of_shortcutBound {n B : ℕ} (hn : 0 < n)
    (hB : ∀ j : ℕ, shortcutStep^[j] n ≤ B) (k : ℕ) :
    (shortcutOddCount k n : ℝ) * (Real.log 3 + Real.log (1 + 1 / (3 * (B : ℝ)))) ≤
      (k : ℝ) * Real.log 2 + (Real.log (B : ℝ) - Real.log (n : ℝ)) := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k n
  have ht : 0 < shortcutStep^[k] n := hi ▸ iterate_collatzStep_pos hn i
  have htR : (0 : ℝ) < shortcutStep^[k] n := by exact_mod_cast ht
  have hBR : (shortcutStep^[k] n : ℝ) ≤ B := by exact_mod_cast hB k
  have hheight := Real.log_le_log htR hBR
  rw [log_shortcutIterate_eq_parityDrift_add_correction hn,
    parityDrift_eq_oddCount] at hheight
  linarith [correctionSum_ge_oddCount_mul hn hB k]

/-- The critical parity drift on an escaping orbit can have only a sublinear
deficit. This uses the pointwise vanishing of the log corrections. -/
theorem eventually_neg_mul_le_shortcutParityDrift_of_unbounded {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, -(ε * (k : ℝ)) ≤ shortcutParityDrift k n := by
  have hshort : ∀ B, ∃ k, B < shortcutStep^[k] n := by
    by_contra! hB
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mp hu)
      ((hasBoundedOrbit_iff_shortcutBound n).mpr hB)
  obtain ⟨B, hlargeB⟩ := exists_nat_gt (2 / ε)
  obtain ⟨J, _, hJ⟩ := exists_last_visit_of_unbounded (le_max_left n B) hshort
  let A := J + 1
  let C := ∑ j ∈ Finset.range A, shortcutLogCorrection (shortcutStep^[j] n)
  have htail (j : ℕ) (hj : A ≤ j) :
      shortcutLogCorrection (shortcutStep^[j] n) ≤ ε / 2 := by
    have hv : B < shortcutStep^[j] n := lt_of_le_of_lt (le_max_right n B) (hJ j (by omega))
    have hvR : (B : ℝ) < shortcutStep^[j] n := by exact_mod_cast hv
    have hvpos : (0 : ℝ) < shortcutStep^[j] n :=
      lt_of_le_of_lt (Nat.cast_nonneg B) hvR
    have hm : (2 : ℝ) < ε * (shortcutStep^[j] n : ℝ) := by
      simpa only [mul_comm] using (div_lt_iff₀ hε).mp (hlargeB.trans hvR)
    apply (shortcutLogCorrection_le _).trans
    apply (div_le_iff₀ (show (0 : ℝ) < 3 * (shortcutStep^[j] n : ℝ) by positivity)).2
    nlinarith only [hm]
  have hsum {k : ℕ} (hk : A ≤ k) :
      (∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)) ≤
        C + (k : ℝ) * (ε / 2) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Finset.sum_range_add]
    change C + (∑ j ∈ Finset.range t, shortcutLogCorrection (shortcutStep^[A + j] n)) ≤ _
    have ht := Finset.sum_le_sum (s := Finset.range t)
      (fun j _ => htail (A + j) (Nat.le_add_right _ _))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
    have htn : (t : ℝ) ≤ ((A + t : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left t A
    exact add_le_add (le_refl C) (ht.trans (mul_le_mul_of_nonneg_right htn (by positivity)))
  have habsorb : ∀ᶠ k : ℕ in atTop,
      (C + Real.log (n : ℝ)) / (ε / 2) ≤ (k : ℝ) :=
    tendsto_atTop.1 tendsto_natCast_atTop_atTop _
  filter_upwards [eventually_ge_atTop A, habsorb] with k hk ha
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k n
  have ht : 0 < shortcutStep^[k] n := hi ▸ iterate_collatzStep_pos hn i
  have htR : (1 : ℝ) ≤ shortcutStep^[k] n := by
    exact_mod_cast (show 1 ≤ shortcutStep^[k] n from ht)
  have hlog := Real.log_nonneg htR
  rw [log_shortcutIterate_eq_parityDrift_add_correction hn] at hlog
  have ha' := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 2)).1 ha
  nlinarith only [hlog, ha', hsum hk]

/-- A bounded positive orbit and an escaping positive orbit have an eventual
positive linear separation between their odd-input counts. -/
theorem exists_eventually_linear_shortcutOddCount_gap {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hb : HasBoundedOrbit n) (hu : HasUnboundedOrbit m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
      δ * (k : ℝ) ≤ (shortcutOddCount k m : ℝ) - shortcutOddCount k n := by
  obtain ⟨B, hB⟩ := (hasBoundedOrbit_iff_shortcutBound n).mp hb
  let L := Real.log 3
  let M := Real.log 2
  let c := Real.log (1 + 1 / (3 * (B : ℝ)))
  let C := Real.log (B : ℝ) - Real.log (n : ℝ)
  have hBR : (0 : ℝ) < B := by
    have hnB : n ≤ B := by simpa using hB 0
    exact_mod_cast hn.trans_le hnB
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hM : 0 < M := Real.log_pos (by norm_num)
  have hc : 0 < c := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have hLc : 0 < L + c := add_pos hL hc
  let η := (M * c) / (L + c)
  have hη : 0 < η := by positivity
  have hηeq : η * (L + c) = M * c := div_mul_cancel₀ _ hLc.ne'
  refine ⟨η / (4 * L), by positivity, ?_⟩
  have hdiv := eventually_neg_mul_le_shortcutParityDrift_of_unbounded hm hu
    (show 0 < η / 2 by positivity)
  have habsorb : ∀ᶠ k : ℕ in atTop, (L * C) / ((η / 4) * (L + c)) ≤ (k : ℝ) :=
    tendsto_atTop.1 tendsto_natCast_atTop_atTop _
  filter_upwards [hdiv, habsorb] with k hd ha
  have hncount := shortcutOddCount_upper_of_shortcutBound hn hB k
  change (shortcutOddCount k n : ℝ) * (L + c) ≤ (k : ℝ) * M + C at hncount
  have hscaled := mul_le_mul_of_nonneg_left hncount hL.le
  rw [parityDrift_eq_oddCount] at hd
  change -(η / 2 * (k : ℝ)) ≤
    (shortcutOddCount k m : ℝ) * L - (k : ℝ) * M at hd
  have hdscaled := mul_le_mul_of_nonneg_right hd hLc.le
  have ha' := (div_le_iff₀ (by positivity : 0 < (η / 4) * (L + c))).1 ha
  have hbalance : η * (L + c) * (k : ℝ) = M * c * (k : ℝ) :=
    congrArg (fun x : ℝ => x * (k : ℝ)) hηeq
  have hgap : η / 4 * (k : ℝ) * (L + c) ≤
      ((shortcutOddCount k m : ℝ) - shortcutOddCount k n) * L * (L + c) := by
    nlinarith only [hscaled, hdscaled, ha', hbalance]
  have hgap' := le_of_mul_le_mul_right hgap hLc
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 4 * L by positivity)).2
  nlinarith only [hgap']

/-- To exclude divergence it suffices to exclude an eventual positive linear
upper-minus-lower odd-count gap for each comparator with bounded lower start. -/
theorem noDivergentOrbit_of_cofinal_adjacent_oddCount_gap
    (h : ∀ z : ℕ, z % 3 = 2 → HasBoundedOrbit (8 * z) →
      ∀ δ : ℝ, 0 < δ → ∀ J : ℕ, ∃ k ≥ J,
        (shortcutOddCount k (8 * z + 1) : ℝ) - shortcutOddCount k (8 * z) < δ * (k : ℝ)) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_iff_adjacent_bounded.2
  intro z hz hb
  by_contra hbu
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit (8 * z + 1)).2 hbu
  obtain ⟨δ, hδ, hgap⟩ :=
    exists_eventually_linear_shortcutOddCount_gap (by omega) (by omega) hb hu
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hgap
  obtain ⟨k, hk, hs⟩ := h z hz hb δ hδ J
  exact (not_lt_of_ge (hJ k hk)) hs

end CollatzConjecture
