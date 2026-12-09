import Collatz.Ledger.CycleNativeEpisodeStreak

namespace CollatzConjecture

/-- The exact numerical contradiction for twenty streaks. The lower odd-period
bound and the polynomial bound for the minimum are explicit inputs. -/
theorem nativeShortcutEpisode_twenty_streak_budget_impossible
    {s k a : ℕ} (hs : s ≤ 20) (hk : 137500000000 ≤ k)
    (hmin : (a : ℝ) + 1 ≤ 485 * (k : ℝ)^15)
    (hbudget : (k : ℝ) * Real.log 2 ≤
      (44 / 17 : ℝ) * Real.log ((a : ℝ) + 1) *
        (∑ i ∈ Finset.range s, (729 / 289 : ℝ)^i)) : False := by
  let K : ℝ := 137500000000
  let H : ℝ := Real.log ((a : ℝ) + 1)
  let L : ℝ := Real.log 2
  let r : ℝ := (k : ℝ) / K
  have hK : 0 < K := by norm_num [K]
  have hkK : K ≤ (k : ℝ) := by dsimp [K]; exact_mod_cast hk
  have hkp : 0 < (k : ℝ) := hK.trans_le hkK
  have hr : 1 ≤ r := (le_div_iff₀ hK).2 (by simpa using hkK)
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hLp : 0 < L := Real.log_pos (by norm_num)
  have hL : (1 / 2 : ℝ) ≤ L := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    dsimp only [L]
    norm_num at h
    linarith
  have hH : 0 ≤ H := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) a])
  have hsum : (∑ i ∈ Finset.range s, (729 / 289 : ℝ)^i) ≤
      ∑ i ∈ Finset.range 20, (729 / 289 : ℝ)^i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs) (by intros; positivity)
  have hc : (44 / 17 : ℝ) * (∑ i ∈ Finset.range 20, (729 / 289 : ℝ)^i) ≤
      184945015 := by norm_num [Finset.sum_range_succ]
  have hsmallBudget : (k : ℝ) * L ≤ 184945015 * H := calc
    _ ≤ (44 / 17 : ℝ) * H * (∑ i ∈ Finset.range s, (729 / 289 : ℝ)^i) := hbudget
    _ ≤ (44 / 17 : ℝ) * H * (∑ i ∈ Finset.range 20, (729 / 289 : ℝ)^i) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((44 / 17 : ℝ) * (∑ i ∈ Finset.range 20, (729 / 289 : ℝ)^i)) * H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hH
  have hKlo : 1 ≤ Real.log K := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ (2 : ℕ))
      (by norm_num [K] : (2 : ℝ)^2 ≤ K)
    rw [Real.log_pow] at h
    norm_num at h
    change (1 / 2 : ℝ) ≤ Real.log 2 at hL
    linarith
  have hKhi : Real.log K ≤ 38 * L := by
    have h := Real.log_le_log hK (by norm_num [K] : K ≤ (2 : ℝ)^38)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hklog : Real.log (k : ℝ) ≤ 38 * L * r := calc
    _ = Real.log K + Real.log r := by
      rw [← Real.log_mul hK.ne' hrp.ne']
      congr 1
      dsimp only [r]
      field_simp
    _ ≤ Real.log K + (r - 1) :=
      add_le_add le_rfl (Real.log_le_sub_one_of_pos hrp)
    _ ≤ Real.log K * r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hKlo) (sub_nonneg.mpr hr)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hKhi hrp.le
  have h485 : Real.log (485 : ℝ) ≤ 9 * L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < 485)
      (by norm_num : (485 : ℝ) ≤ 2^9)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hHhi : H ≤ 579 * L * r := calc
    _ ≤ Real.log ((485 : ℝ) * (k : ℝ)^15) :=
      Real.log_le_log (by positivity) hmin
    _ = Real.log 485 + 15 * Real.log (k : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
    _ ≤ 9 * L + 15 * (38 * L * r) :=
      add_le_add h485 (mul_le_mul_of_nonneg_left hklog (by positivity))
    _ ≤ 9 * L * r + 15 * (38 * L * r) := by
      have hLr : 9 * L ≤ 9 * L * r := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hr (show 0 ≤ 9 * L by positivity)
      exact add_le_add hLr le_rfl
    _ = _ := by ring
  have hclose : (184945015 : ℝ) * (579 * L * r) < (k : ℝ) * L := calc
    _ = ((184945015 : ℝ) * 579 / K) * ((k : ℝ) * L) := by dsimp only [r]; ring
    _ < _ := mul_lt_of_lt_one_left (mul_pos hkp hLp) (by norm_num [K])
  exact (not_lt_of_ge (hsmallBudget.trans
    (mul_le_mul_of_nonneg_left hHhi (by positivity)))) hclose

/-- Twenty chronological streaks cannot carry the published odd-period lower
bound when the starting minimum has the stated polynomial upper bound. -/
theorem nativeShortcutEpisode_no_twenty_streak_partition
    {s k : ℕ} (x m l e : ℕ → ℕ) (hs : s ≤ 20) (hk : 137500000000 ≤ k)
    (hmin : (x 0 : ℝ) + 1 ≤ 485 * (k : ℝ)^15)
    (hcount : ∑ i ∈ Finset.range s, m i * e i = k)
    (hp : ∀ i < s, 0 < e i)
    (he : ∀ i < s, ∀ j < e i,
      NativeShortcutEpisode (m i) (l i) (shortcutStep^[(m i + l i) * j] (x i)))
    (hf : ∀ i < s, shortcutStep^[m i + l i] (x i) ≠ x i)
    (hNext : ∀ i < s, x (i + 1) = shortcutStep^[(m i + l i) * e i] (x i)) : False := by
  have hbudget := nativeShortcutEpisode_streak_partition_log_bound s x m l e hp he hf hNext
  have hcountR : (∑ i ∈ Finset.range s, ((m i * e i : ℕ) : ℝ)) = (k : ℝ) := by
    exact_mod_cast hcount
  rw [hcountR] at hbudget
  exact nativeShortcutEpisode_twenty_streak_budget_impossible hs hk hmin hbudget

#print axioms nativeShortcutEpisode_twenty_streak_budget_impossible
#print axioms nativeShortcutEpisode_no_twenty_streak_partition

end CollatzConjecture
