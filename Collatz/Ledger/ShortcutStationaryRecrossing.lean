import Collatz.Ledger.ShortcutStationaryOnset

/-! # Recrossing the first scales of a stationary survival profile -/

namespace CollatzConjecture

open Finset

private theorem weight_at_odd_image {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    {n : ℕ} (hno : Odd n) :
    p (shortcutStep n) / (shortcutStep n : ℝ) = (2 / 3 : ℝ) * (p n / (n : ℝ)) := by
  let y := shortcutStep n
  have hzero : shortcutSurvival 0 y = 1 := by
    simp [shortcutSurvival, shortcutPrefixCorrection]
  have hj : shortcutSurvival 1 n / (n : ℝ) = (3 / 2 : ℝ) * (1 / (y : ℝ)) := by
    simpa only [zero_add, pow_one, pow_zero, one_mul, show shortcutStep n = y from rfl, hzero]
      using shortcutPoweredSurvival_succ_odd 0 0 hno
  have hw : p n / (n : ℝ) = (3 / 2 : ℝ) * (p y / (y : ℝ)) := by
    calc
      _ = (shortcutSurvival 1 n / (n : ℝ)) * p y := by rw [hp n]; ring
      _ = _ := by rw [hj]; ring
  change p y / (y : ℝ) = _
  linarith only [hw]

/-- Every residue-two label has one odd shortcut parent, whose weight is
three halves that of the label under stationary survival transport. -/
theorem harmonicResidueTwoSum_eq_stationary_odd_parents {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (X : ℕ) :
    harmonicResidueTwoSum p X = (2 / 3 : ℝ) *
      ∑ n ∈ (Icc 1 ((2 * X - 1) / 3)).filter Odd, p n / (n : ℝ) := by
  unfold harmonicResidueTwoSum
  rw [mul_sum]
  apply sum_bij (fun y _ => (2 * y - 1) / 3)
  · intro y hy
    simp only [mem_filter, mem_Icc, Nat.odd_iff] at hy ⊢
    omega
  · intro y hy z hz heq
    simp only [mem_filter, mem_Icc] at hy hz
    omega
  · intro n hn
    simp only [mem_filter, mem_Icc, Nat.odd_iff] at hn
    refine ⟨(3 * n + 1) / 2, ?_, by omega⟩
    simp only [mem_filter, mem_Icc]
    omega
  · intro y hy
    let n := (2 * y - 1) / 3
    have hyr := (mem_filter.mp hy).2
    have hno : Odd n := Nat.odd_iff.mpr (by dsimp [n]; omega)
    have hstep : shortcutStep n = y := by
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hno)]
      dsimp [n]
      omega
    simpa only [hstep] using weight_at_odd_image hp hno

private theorem sum_add_single_le {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {s t : Finset ℕ} (hst : s ⊆ t) {a : ℕ} (hat : a ∈ t) (has : a ∉ s) :
    (∑ n ∈ s, w n) + w a ≤ ∑ n ∈ t, w n := by
  have h := sum_le_sum_of_subset_of_nonneg (insert_subset hat hst)
    (fun n _ _ => hw n)
  rw [sum_insert has] at h
  simpa only [add_comm (w a)] using h

/-- The additional residue-two weights through `2*a` must come from odd
parents below the first image. The doubled minimum supplies an extra negative term. -/
theorem harmonicResidueContrast_recrossing_of_mod_three_zero {p : ℕ → ℝ} {a : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (ha : 0 < a) (hap : 0 < p a)
    (hmin : ∀ n, 0 < n → 0 < p n → a ≤ n) (hm : a % 3 = 0) :
    harmonicResidueContrast p (2 * a) ≤
      -(p a / (a : ℝ)) / 54 - harmonicResidueContrast p (shortcutStep a) / 3 := by
  obtain ⟨ha1, ha4, _⟩ := shortcutStationary_minimum_residues hp ha hap hmin
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  let y := shortcutStep a
  have hstep : y = (3 * a + 1) / 2 := by
    simp [y, shortcutStep, Nat.not_even_iff_odd.mpr hao]
  have hay : a < y := by omega
  have hy2a : y < 2 * a := by omega
  have hpre : (2 * y - 1) / 3 = a := by
    have := Nat.odd_iff.mp hao
    omega
  let w : ℕ → ℝ := fun n => p n / (n : ℝ)
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg (hnonneg n) (Nat.cast_nonneg n)
  have hres : harmonicResidueTwoSum p y = (2 / 3 : ℝ) * w a := by
    rw [harmonicResidueTwoSum_eq_stationary_odd_parents hp, hpre]
    change (2 / 3 : ℝ) * (∑ n ∈ (Icc 1 a).filter Odd, w n) = _
    congr 1
    apply sum_eq_single_of_mem a (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, le_rfl⟩, hao⟩)
    intro n hn hne
    obtain ⟨hn1, hna⟩ := mem_Icc.mp (mem_filter.mp hn).1
    have hnzero : p n = 0 := le_antisymm
      (le_of_not_gt fun hpos => hne (le_antisymm hna (hmin n hn1 hpos))) (hnonneg n)
    simp [w, hnzero]
  let L := (2 * (2 * a) - 1) / 3
  have hLy : L < y := by dsimp [L]; omega
  have hsubset : (Icc 1 L).filter Odd ⊆ Icc 1 y := by
    intro n hn
    obtain ⟨hn1, hnL⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨hn1, hnL.trans hLy.le⟩
  have hmissing : y ∉ (Icc 1 L).filter Odd := by
    intro h
    exact (not_le_of_gt hLy) (mem_Icc.mp (mem_filter.mp h).1).2
  have hyweight : w y = (2 / 3 : ℝ) * w a := weight_at_odd_image hp hao
  have hparent := sum_add_single_le hw hsubset (mem_Icc.mpr ⟨ha.trans hay, le_rfl⟩) hmissing
  change (∑ n ∈ (Icc 1 L).filter Odd, w n) + w y ≤ harmonicSum p y at hparent
  have hres2 : harmonicResidueTwoSum p (2 * a) ≤
      (2 / 3 : ℝ) * (harmonicSum p y - w y) := by
    rw [harmonicResidueTwoSum_eq_stationary_odd_parents hp]
    exact mul_le_mul_of_nonneg_left ((le_sub_iff_add_le).mpr hparent) (by norm_num)
  have he : Even (2 * a) := Nat.even_iff.mpr (by omega)
  have hdouble : w (2 * a) = w a / 2 := by
    have hj : shortcutSurvival 1 (2 * a) = 1 := by
      simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, he]
    have hs : shortcutStep (2 * a) = a := by rw [shortcutStep, ite_eq_left he]; omega
    have hp2 : p (2 * a) = p a := by rw [hp (2 * a), hj, hs, one_mul]
    simp only [w, hp2, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hunion : Icc 1 (2 * a) = Icc 1 y ∪ Ioc y (2 * a) := by
    ext n
    simp only [mem_Icc, mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Icc 1 y) (Ioc y (2 * a)) := by
    refine disjoint_left.mpr ?_
    simp only [mem_Icc, mem_Ioc]
    omega
  have htot : harmonicSum p (2 * a) = harmonicSum p y + (∑ n ∈ Ioc y (2 * a), w n) := by
    unfold harmonicSum
    rw [hunion, sum_union hd]
  have hresdiff : harmonicResidueTwoSum p (2 * a) = harmonicResidueTwoSum p y +
      (∑ n ∈ (Ioc y (2 * a)).filter (fun n => n % 3 = 2), w n) := by
    unfold harmonicResidueTwoSum
    rw [sum_filter, hunion, sum_union hd, ← sum_filter, ← sum_filter]
  have h2miss : 2 * a ∉ (Ioc y (2 * a)).filter (fun n => n % 3 = 2) := by
    intro h
    have := (mem_filter.mp h).2
    omega
  have hall := sum_add_single_le hw (filter_subset _ _) (mem_Ioc.mpr ⟨hy2a, le_rfl⟩) h2miss
  change (∑ n ∈ (Ioc y (2 * a)).filter (fun n => n % 3 = 2), w n) + w (2 * a) ≤
    ∑ n ∈ Ioc y (2 * a), w n at hall
  change harmonicResidueContrast p (2 * a) ≤ -w a / 54 - harmonicResidueContrast p y / 3
  unfold harmonicResidueContrast
  linarith only [hres, hyweight, hres2, hdouble, htot, hresdiff, hall]

/-- If the first image has positive contrast, the contrast at double the minimum
is strictly negative by a fixed fraction of the first weight. -/
theorem harmonicResidueContrast_at_double_lt_of_first_image_pos {p : ℕ → ℝ} {a : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (ha : 0 < a) (hap : 0 < p a)
    (hmin : ∀ n, 0 < n → 0 < p n → a ≤ n)
    (hpos : 0 < harmonicResidueContrast p (shortcutStep a)) :
    harmonicResidueContrast p (2 * a) < -(p a / (a : ℝ)) / 54 := by
  have hmod := shortcutStationary_minimum_mod_twentyFour_of_first_image_pos hp hnonneg ha hap hmin hpos
  have hbound := harmonicResidueContrast_recrossing_of_mod_three_zero hp hnonneg ha hap hmin
    (by omega : a % 3 = 0)
  linarith only [hbound, hpos]

/-- At the first image or at double the minimum, there is a quantitatively
negative contrast for every stationary profile with a least positive source. -/
theorem harmonicResidueContrast_min_first_image_double_le {p : ℕ → ℝ} {a : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (ha : 0 < a) (hap : 0 < p a)
    (hmin : ∀ n, 0 < n → 0 < p n → a ≤ n) :
    min (harmonicResidueContrast p (shortcutStep a)) (harmonicResidueContrast p (2 * a)) ≤
      -(p a / (a : ℝ)) / 72 := by
  obtain ⟨_, _, hmod⟩ := shortcutStationary_minimum_residues hp ha hap hmin
  by_cases hzero : a % 3 = 0
  · have hbound := harmonicResidueContrast_recrossing_of_mod_three_zero hp hnonneg ha hap hmin hzero
    by_contra! h
    linarith only [hbound, h.trans_le (min_le_left _ _), h.trans_le (min_le_right _ _)]
  · have hbound := harmonicResidueContrast_le_at_first_stationary_image_of_mod_three_one
      hp hnonneg ha hap hmin (by omega : a % 3 = 1)
    have hw : 0 ≤ p a / (a : ℝ) := div_nonneg (hnonneg a) (Nat.cast_nonneg a)
    exact (min_le_left _ _).trans (by linarith only [hbound, hw])

#print axioms harmonicResidueTwoSum_eq_stationary_odd_parents
#print axioms harmonicResidueContrast_recrossing_of_mod_three_zero
#print axioms harmonicResidueContrast_at_double_lt_of_first_image_pos
#print axioms harmonicResidueContrast_min_first_image_double_le

end CollatzConjecture
