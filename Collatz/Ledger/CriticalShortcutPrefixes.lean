import Collatz.Ledger.AdjacentOddCount
import Collatz.Ledger.SignedShortcutClock

/-! # Prefix requirements at suffix minima of escaping shortcut orbits -/

namespace CollatzConjecture

open Filter Function

/-- Every affine slope through clock `H` is at least one after division by
its power of two. -/
def HasCriticalShortcutPrefixes (H y : ℕ) : Prop :=
  ∀ h ≤ H, 2 ^ h ≤ shortcutSlope h y

/-- Integer spacing of the slopes rules out a contracting word that never drops
below its start, provided the height is large relative to its length. -/
theorem two_pow_le_shortcutSlope_of_no_drop {y h : ℕ} (hy : 0 < y)
    (hmin : ∀ j ≤ h, y ≤ shortcutStep^[j] y) (hsize : h * 2 ^ h < 3 * y) :
    2 ^ h ≤ shortcutSlope h y := by
  by_contra! hs
  let R : ℝ := (2 : ℝ) ^ h
  let S : ℝ := shortcutSlope h y
  have hR : 0 < R := by positivity
  have hS : 0 < S := by
    simp only [S, shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hs₁ : S + 1 ≤ R := by
    dsimp [S, R]
    exact_mod_cast (Nat.succ_le_of_lt hs)
  have hfrac : S / R ≤ 1 - 1 / R := by
    apply (div_le_iff₀ hR).2
    calc
      S ≤ R - 1 := by linarith
      _ = (1 - 1 / R) * R := by field_simp
  have hdrift : shortcutParityDrift h y ≤ -(1 / R) := by
    rw [shortcutParityDrift, ← Real.log_pow, ← Real.log_div hS.ne' hR.ne']
    linarith [Real.log_le_sub_one_of_pos (div_pos hS hR)]
  have hcorr (j : ℕ) (hj : j ∈ Finset.range h) :
      shortcutLogCorrection (shortcutStep^[j] y) ≤ 1 / (3 * (y : ℝ)) := by
    have hs' : (y : ℝ) ≤ shortcutStep^[j] y := by
      exact_mod_cast hmin j (Finset.mem_range.mp hj).le
    exact (shortcutLogCorrection_le _).trans
      (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hsum := Finset.sum_le_sum hcorr
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hsmall : (h : ℝ) / (3 * (y : ℝ)) < 1 / R := by
    apply (div_lt_div_iff₀ (by positivity : 0 < 3 * (y : ℝ)) hR).2
    rw [one_mul]
    dsimp [R]
    exact_mod_cast hsize
  have hsmall' : (h : ℝ) * (1 / (3 * (y : ℝ))) < 1 / R := by
    simpa only [div_eq_mul_inv, one_mul] using hsmall
  have hyh : (y : ℝ) ≤ shortcutStep^[h] y := by exact_mod_cast hmin h le_rfl
  have hlog := Real.log_le_log hyR hyh
  rw [log_shortcutIterate_eq_parityDrift_add_correction hy] at hlog
  linarith only [hlog, hdrift, hsum, hsmall']

/-- An escaping orbit has a suffix minimum of arbitrarily large height after
any prescribed starting clock. -/
theorem exists_shortcutSuffixMinimum_above_of_unbounded {n : ℕ}
    (hu : HasUnboundedOrbit n) (X K : ℕ) :
    ∃ t ≥ K, X < shortcutStep^[t] n ∧
      ∀ j : ℕ, shortcutStep^[t] n ≤ shortcutStep^[j] (shortcutStep^[t] n) := by
  classical
  have hshort : ∀ B, ∃ k, B < shortcutStep^[k] n := by
    by_contra! hB
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mp hu)
      ((hasBoundedOrbit_iff_shortcutBound n).mpr hB)
  let B := max n (max X (shortcutStep^[K] n))
  obtain ⟨u, _, huB⟩ := exists_last_visit_of_unbounded (show n ≤ B from le_max_left _ _) hshort
  have hXu : X ≤ B := (le_max_left X _).trans (le_max_right n _)
  have hKu : K ≤ u := by
    by_contra! h
    exact (not_lt_of_ge ((le_max_right X (shortcutStep^[K] n)).trans
      (le_max_right n _))) (huB K h)
  have hex : ∃ y, ∃ t > u, shortcutStep^[t] n = y :=
    ⟨shortcutStep^[u + 1] n, u + 1, by omega, rfl⟩
  obtain ⟨t, ht, hmin⟩ := Nat.find_spec hex
  refine ⟨t, hKu.trans ht.le, hXu.trans_lt (huB t ht), fun j => ?_⟩
  rw [← iterate_add_apply, hmin]
  exact Nat.find_min' hex ⟨j + t, by omega, rfl⟩

/-- Escaping orbits visit the critical-prefix sets at every depth, with
witnesses arbitrarily late on the same orbit. -/
theorem exists_criticalShortcutPrefixes_of_unbounded {n : ℕ} (hu : HasUnboundedOrbit n)
    (H K : ℕ) : ∃ t ≥ K, HasCriticalShortcutPrefixes H (shortcutStep^[t] n) := by
  obtain ⟨t, ht, hhigh, hmin⟩ :=
    exists_shortcutSuffixMinimum_above_of_unbounded hu (H * 2 ^ H) K
  refine ⟨t, ht, fun h hh => ?_⟩
  have hle : h * 2 ^ h ≤ H * 2 ^ H :=
    Nat.mul_le_mul hh (Nat.pow_le_pow_right (by decide) hh)
  exact two_pow_le_shortcutSlope_of_no_drop (by omega) (fun j _ => hmin j) (by omega)

/-- Escape is equivalent to visiting critical-prefix sets at arbitrarily
large depths along one positive orbit. -/
theorem hasUnboundedOrbit_iff_criticalShortcutPrefixes {n : ℕ} (hn : 0 < n) :
    HasUnboundedOrbit n ↔ ∀ H : ℕ, ∃ t : ℕ, HasCriticalShortcutPrefixes H (shortcutStep^[t] n) := by
  constructor
  · intro hu H
    obtain ⟨t, _, ht⟩ := exists_criticalShortcutPrefixes_of_unbounded hu H 0
    exact ⟨t, ht⟩
  · intro hc
    apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2
    intro hb
    obtain ⟨B, hB⟩ := (hasBoundedOrbit_iff_shortcutBound n).mp hb
    let L := Real.log 3
    let M := Real.log 2
    let c := Real.log (1 + 1 / (3 * (B : ℝ)))
    have hBR : (0 : ℝ) < B := by
      have hnB : n ≤ B := by simpa using hB 0
      exact_mod_cast hn.trans_le hnB
    have hL : 0 < L := Real.log_pos (by norm_num)
    have hM : 0 < M := Real.log_pos (by norm_num)
    have hc' : 0 < c := Real.log_pos (lt_add_of_pos_right _ (by positivity))
    obtain ⟨H, hH⟩ := exists_nat_gt ((Real.log (B : ℝ) * L) / (M * c))
    obtain ⟨t, ht⟩ := hc H
    let y := shortcutStep^[t] n
    have hy : 0 < y := by
      change 0 < shortcutStep^[t] n
      obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
      exact hi ▸ iterate_collatzStep_pos hn i
    have hyB (j : ℕ) : shortcutStep^[j] y ≤ B := by
      rw [show y = shortcutStep^[t] n from rfl, ← iterate_add_apply]
      exact hB (j + t)
    have hyR : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y from hy)
    have hlower := ht H le_rfl
    rw [shortcutSlope_eq_three_pow] at hlower
    have hlowerR : (2 : ℝ) ^ H ≤ (3 : ℝ) ^ shortcutOddCount H y := by
      exact_mod_cast hlower
    have hlog := Real.log_le_log (by positivity) hlowerR
    rw [Real.log_pow, Real.log_pow] at hlog
    change (H : ℝ) * M ≤ (shortcutOddCount H y : ℝ) * L at hlog
    have hu := shortcutOddCount_upper_of_shortcutBound hy hyB H
    change (shortcutOddCount H y : ℝ) * (L + c) ≤
      (H : ℝ) * M + (Real.log (B : ℝ) - Real.log (y : ℝ)) at hu
    have hcorr : (shortcutOddCount H y : ℝ) * c ≤ Real.log (B : ℝ) := by
      nlinarith only [hlog, hu, Real.log_nonneg hyR]
    have hsmall := mul_le_mul_of_nonneg_right hlog hc'.le
    have hbound := mul_le_mul_of_nonneg_right hcorr hL.le
    have hbig := (div_lt_iff₀ (mul_pos hM hc')).mp hH
    nlinarith only [hsmall, hbound, hbig]

/-- With a uniform bound on accumulated corrections, one and the same suffix
has critical prefixes at every depth. Such suffixes occur arbitrarily late. -/
theorem exists_all_criticalShortcutPrefixes_of_unbounded_of_correction_bound {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) {C : ℝ}
    (hC : ∀ k, (∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)) ≤ C)
    (K : ℕ) : ∃ t ≥ K, ∀ H : ℕ, HasCriticalShortcutPrefixes H (shortcutStep^[t] n) := by
  let D := fun k => shortcutParityDrift k n
  have hD : Tendsto D atTop atTop := tendsto_shortcutParityDrift_of_unbounded hn hu hC
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hD (D K + 1))
  let W := Finset.Icc K (max K N)
  have hK : K ∈ W := Finset.mem_Icc.2 ⟨le_rfl, le_max_left _ _⟩
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image W D ⟨K, hK⟩
  have htK := (Finset.mem_Icc.mp ht).1
  have hmin (k : ℕ) (hk : K ≤ k) : D t ≤ D k := by
    by_cases hmem : k ≤ max K N
    · exact htmin k (Finset.mem_Icc.2 ⟨hk, hmem⟩)
    · exact (htmin K hK).trans
        ((le_add_of_nonneg_right zero_le_one).trans (hN k (by omega)))
  refine ⟨t, htK, fun H h _ => ?_⟩
  have hadd : D (t + h) = D t + shortcutParityDrift h (shortcutStep^[t] n) := by
    simp only [D, shortcutParityDrift, shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, shortcutOddCount_add, Nat.cast_add]
    ring
  have hnonneg : 0 ≤ shortcutParityDrift h (shortcutStep^[t] n) := by
    linarith [hmin (t + h) (htK.trans (Nat.le_add_right _ _))]
  by_contra! hlt
  have hltR : (shortcutSlope h (shortcutStep^[t] n) : ℝ) < (2 : ℝ) ^ h := by
    exact_mod_cast hlt
  have hSp : (0 : ℝ) < shortcutSlope h (shortcutStep^[t] n) := by
    simp only [shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have hlog := Real.log_lt_log hSp hltR
  rw [Real.log_pow] at hlog
  exact (not_lt_of_ge hnonneg) (sub_neg.mpr hlog)

end CollatzConjecture
