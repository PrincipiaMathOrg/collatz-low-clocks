import Collatz.Ledger.ShortcutSignedSource

/-! # The first occupied scales of a stationary survival profile -/

namespace CollatzConjecture

open Finset

private theorem stationary_positive_iff {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (n : ℕ) :
    0 < p n ↔ 0 < p (shortcutStep n) := by
  rw [hp n]
  exact mul_pos_iff_of_pos_left (by unfold shortcutSurvival; positivity)

private theorem shortcut_odd_preimage_at_residue_two {y : ℕ} (hy : y % 3 = 2) :
    let x := (2*y-1)/3
    0 < x ∧ Odd x ∧ 3*x+1 = 2*y ∧ shortcutStep x = y := by
  dsimp
  let x := (2*y-1)/3
  have hx : 3*x+1 = 2*y := by dsimp [x]; omega
  have ho : Odd x := Nat.odd_iff.mpr (by omega)
  refine ⟨by omega, ho, hx, ?_⟩
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho), hx]
  omega

private theorem stationary_residue_two_above_min {p : ℕ → ℝ} {a y : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hmin : ∀ n, 0 < n → 0 < p n → a ≤ n) (hy : y % 3 = 2) (hyp : 0 < p y) :
    3*a+1 ≤ 2*y := by
  obtain ⟨hx, _, hdouble, hstep⟩ := shortcut_odd_preimage_at_residue_two hy
  have hpos := (stationary_positive_iff hp ((2*y-1)/3)).2 (hstep.symm ▸ hyp)
  have hm := hmin _ hx hpos
  omega

/-- The least positive source of a stationary survival profile exceeds one,
has its two lowest binary digits equal to one, and avoids residue two modulo three. -/
theorem shortcutStationary_minimum_residues {p : ℕ → ℝ} {a : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (ha : 0 < a) (hap : 0 < p a) (hmin : ∀ n, 0 < n → 0 < p n → a ≤ n) :
    1 < a ∧ a % 4 = 3 ∧ a % 3 ≠ 2 := by
  have h12 : shortcutStep 1 = 2 := by decide
  have h21 : shortcutStep 2 = 1 := by decide
  have hJ1 : shortcutSurvival 1 1 = 3/4 := by
    rw [shortcutSurvival_one_eq_odd_image_factor (by decide : Odd 1), h12]
    norm_num
  have hJ2 : shortcutSurvival 1 2 = 1 := by
    simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, (by decide : Even 2)]
  have h0 : p 1 = 0 := by
    have h1 := hp 1
    have h2 := hp 2
    rw [hJ1, h12] at h1
    rw [hJ2, h21] at h2
    linarith only [h1, h2]
  have ha1 : 1 < a := by
    by_contra h
    have heq : a = 1 := by omega
    rw [heq, h0] at hap
    exact lt_irrefl 0 hap
  have hodd : Odd a := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hstep : shortcutStep a = a/2 := by simp [shortcutStep, he]
    have hpos := (stationary_positive_iff hp a).1 hap
    rw [hstep] at hpos
    have hmono := hmin _ (by omega : 0 < a/2) hpos
    omega
  have hy : shortcutStep a = (3*a+1)/2 := by
    simp [shortcutStep, Nat.not_even_iff_odd.mpr hodd]
  have hmod4 : a % 4 = 3 := by
    by_contra h
    have hpar := Nat.odd_iff.mp hodd
    have he : Even ((3*a+1)/2) := Nat.even_iff.mpr (by omega)
    have hz : shortcutStep (shortcutStep a) = (3*a+1)/2/2 := by
      rw [hy, shortcutStep, ite_eq_left he]
    have hpz := (stationary_positive_iff hp (shortcutStep a)).1 ((stationary_positive_iff hp a).1 hap)
    rw [hz] at hpz
    have hh := hmin _ (by omega : 0 < (3*a+1)/2/2) hpz
    omega
  refine ⟨ha1, hmod4, ?_⟩
  intro hm
  have hle := stationary_residue_two_above_min hp hmin hm hap
  omega

/-- Before the first odd image, the centered residue contrast is strictly
negative, with magnitude at least one third of the first weight. -/
theorem harmonicResidueContrast_le_at_stationary_onset {p : ℕ → ℝ} {a X : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (ha : 0 < a)
    (hmin : ∀ n, 0 < n → 0 < p n → a ≤ n)
    (hXa : a ≤ X) (hX : 2*X < 3*a+1) :
    harmonicResidueContrast p X ≤ -(p a / (a : ℝ))/3 := by
  have hres : harmonicResidueTwoSum p X = 0 := by
    unfold harmonicResidueTwoSum
    apply sum_eq_zero
    intro n hn
    have ⟨hnI, hm⟩ := mem_filter.mp hn
    have hnX := (mem_Icc.mp hnI).2
    have hnzero : p n = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (hnonneg n)
      intro hpos
      have hle := stationary_residue_two_above_min hp hmin hm hpos
      omega
    simp [hnzero]
  have hbase : p a / (a : ℝ) ≤ harmonicSum p X := by
    apply single_le_sum (fun n _ => div_nonneg (hnonneg n) (Nat.cast_nonneg n))
    exact mem_Icc.mpr ⟨ha, hXa⟩
  rw [harmonicResidueContrast, hres]
  linarith only [hbase]

private theorem stationary_odd_weight {p : ℕ → ℝ} (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    {n : ℕ} (ho : Odd n) :
    p n / (n : ℝ) = (3/2 : ℝ) * (p (shortcutStep n) / (shortcutStep n : ℝ)) := by
  have hzero : shortcutSurvival 0 (shortcutStep n) = 1 := by
    simp [shortcutSurvival, shortcutPrefixCorrection]
  have h : shortcutSurvival 1 n / (n : ℝ) = (3/2 : ℝ) * (1 / (shortcutStep n : ℝ)) := by
    simpa only [zero_add, pow_one, pow_zero, one_mul, hzero] using
      shortcutPoweredSurvival_succ_odd 0 0 ho
  calc
    _ = (shortcutSurvival 1 n / (n : ℝ)) * p (shortcutStep n) := by rw [hp n]; ring
    _ = _ := by rw [h]; ring

private theorem stationary_even_weight {p : ℕ → ℝ} (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    {n : ℕ} (hn : 0 < n) (he : Even n) :
    p n / (n : ℝ) = (1/2 : ℝ) * (p (shortcutStep n) / (shortcutStep n : ℝ)) := by
  have hzero : shortcutSurvival 0 (shortcutStep n) = 1 := by
    simp [shortcutSurvival, shortcutPrefixCorrection]
  have h : shortcutSurvival 1 n / (n : ℝ) = (1/2 : ℝ) * (1 / (shortcutStep n : ℝ)) := by
    simpa only [zero_add, pow_one, hzero] using shortcutPoweredSurvival_succ_even 0 1 hn he
  calc
    _ = (shortcutSurvival 1 n / (n : ℝ)) * p (shortcutStep n) := by rw [hp n]; ring
    _ = _ := by rw [h]; ring

private theorem harmonicResidueContrast_first_image_le_of_intermediate
    {p : ℕ → ℝ} {a b : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (ha : 0 < a) (hao : Odd a)
    (hmin : ∀ n, 0 < n → 0 < p n → a ≤ n)
    (hab : a < b) (hby : b < shortcutStep a) :
    harmonicResidueContrast p (shortcutStep a) ≤
      (p a / (a : ℝ))/9 - (p b / (b : ℝ))/3 := by
  let y := shortcutStep a
  have hy : 2*y = 3*a+1 := by
    have hpar := Nat.odd_iff.mp hao
    unfold y
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hao)]
    omega
  have hym : y % 3 = 2 := by omega
  change b < y at hby
  have hay : a < y := hab.trans hby
  have hyweight := stationary_odd_weight hp hao
  change p a / (a : ℝ) = (3/2 : ℝ) * (p y / (y : ℝ)) at hyweight
  have hres : harmonicResidueTwoSum p y = p y / (y : ℝ) := by
    unfold harmonicResidueTwoSum
    apply sum_eq_single_of_mem y (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.trans hay, le_rfl⟩, hym⟩)
    intro n hn hny
    have ⟨hnI, hnm⟩ := mem_filter.mp hn
    have hnY := (mem_Icc.mp hnI).2
    have hnzero : p n = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (hnonneg n)
      intro hpos
      have hle := stationary_residue_two_above_min hp hmin hnm hpos
      omega
    simp [hnzero]
  have hsum : p a/(a : ℝ) + p b/(b : ℝ) + p y/(y : ℝ) ≤ harmonicSum p y := by
    have hsub : ({a,b,y} : Finset ℕ) ⊆ Icc 1 y := by
      intro n hn
      simp only [mem_insert, mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> exact mem_Icc.mpr ⟨by omega, by omega⟩
    have h := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => div_nonneg (hnonneg n) (Nat.cast_nonneg n))
    change (∑ n ∈ ({a,b,y} : Finset ℕ), p n / (n : ℝ)) ≤ harmonicSum p y at h
    simpa [hab.ne, hay.ne, hby.ne, add_assoc] using h
  change harmonicResidueContrast p y ≤ _
  rw [harmonicResidueContrast, hres]
  linarith only [hsum, hyweight]

/-- A forced odd predecessor of the double keeps the contrast negative at
the first image when the least source is one modulo three. -/
theorem harmonicResidueContrast_le_at_first_stationary_image_of_mod_three_one
    {p : ℕ → ℝ} {a : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (ha : 0 < a) (hap : 0 < p a)
    (hmin : ∀ n, 0 < n → 0 < p n → a ≤ n) (hm : a % 3 = 1) :
    harmonicResidueContrast p (shortcutStep a) ≤ -(5/36 : ℝ) * (p a / (a : ℝ)) := by
  obtain ⟨ha1, ha4, _⟩ := shortcutStationary_minimum_residues hp ha hap hmin
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  have hy : shortcutStep a = (3*a+1)/2 := by
    simp [shortcutStep, Nat.not_even_iff_odd.mpr hao]
  let b := (2*(2*a)-1)/3
  have hbInput : (2*a) % 3 = 2 := by omega
  obtain ⟨_, hbo, hbTwice, hbStep⟩ := shortcut_odd_preimage_at_residue_two hbInput
  change Odd b at hbo
  change 3*b+1=2*(2*a) at hbTwice
  change shortcutStep b = 2*a at hbStep
  have hab : a < b := by omega
  have hby : b < shortcutStep a := by omega
  have h2ae : Even (2*a) := Nat.even_iff.mpr (by omega)
  have hstep2a : shortcutStep (2*a) = a := by rw [shortcutStep, ite_eq_left h2ae]; omega
  have hbweight := stationary_odd_weight hp hbo
  have haweight := stationary_even_weight hp (show 0 < 2*a by omega) h2ae
  rw [hstep2a] at haweight
  rw [hbStep] at hbweight
  have hbound := harmonicResidueContrast_first_image_le_of_intermediate hp hnonneg ha hao hmin hab hby
  linarith only [hbound, hbweight, haweight]

/-- Two odd steps followed by a halving supply a second intermediate weight
when the least source is three modulo eight. -/
theorem harmonicResidueContrast_le_at_first_stationary_image_of_mod_eight_three
    {p : ℕ → ℝ} {a : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (ha : 0 < a) (hap : 0 < p a)
    (hmin : ∀ n, 0 < n → 0 < p n → a ≤ n) (hm : a % 8 = 3) :
    harmonicResidueContrast p (shortcutStep a) ≤ -(5/27 : ℝ) * (p a / (a : ℝ)) := by
  have ha1 := (shortcutStationary_minimum_residues hp ha hap hmin).1
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  let y := shortcutStep a
  let z := shortcutStep y
  let v := shortcutStep z
  have hy : y = (3*a+1)/2 := by simp [y, shortcutStep, Nat.not_even_iff_odd.mpr hao]
  have hyo : Odd y := Nat.odd_iff.mpr (by omega)
  have hz : z = (3*y+1)/2 := by simp [z, shortcutStep, Nat.not_even_iff_odd.mpr hyo]
  have hze : Even z := Nat.even_iff.mpr (by omega)
  have hv : v = z/2 := by simp [v, shortcutStep, hze]
  have hav : a < v := by omega
  have hvy : v < shortcutStep a := by change v < y; omega
  have hwa := stationary_odd_weight hp hao
  have hwy := stationary_odd_weight hp hyo
  have hwz := stationary_even_weight hp (show 0 < z by omega) hze
  change p a / (a : ℝ) = (3/2 : ℝ) * (p y / (y : ℝ)) at hwa
  change p y / (y : ℝ) = (3/2 : ℝ) * (p z / (z : ℝ)) at hwy
  change p z / (z : ℝ) = (1/2 : ℝ) * (p v / (v : ℝ)) at hwz
  have hbound := harmonicResidueContrast_first_image_le_of_intermediate hp hnonneg ha hao hmin hav hvy
  linarith only [hbound, hwa, hwy, hwz]

/-- Positivity at the first odd image forces the remaining class modulo twenty-four. -/
theorem shortcutStationary_minimum_mod_twentyFour_of_first_image_pos
    {p : ℕ → ℝ} {a : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (ha : 0 < a) (hap : 0 < p a)
    (hmin : ∀ n, 0 < n → 0 < p n → a ≤ n)
    (hpos : 0 < harmonicResidueContrast p (shortcutStep a)) :
    a % 24 = 15 := by
  obtain ⟨_, hm4, hm3⟩ := shortcutStationary_minimum_residues hp ha hap hmin
  have hweight : 0 < p a / (a : ℝ) := div_pos hap (by exact_mod_cast ha)
  have hn3 : a % 3 ≠ 1 := by
    intro h
    have hbound := harmonicResidueContrast_le_at_first_stationary_image_of_mod_three_one
      hp hnonneg ha hap hmin h
    linarith only [hbound, hweight, hpos]
  have hn8 : a % 8 ≠ 3 := by
    intro h
    have hbound := harmonicResidueContrast_le_at_first_stationary_image_of_mod_eight_three
      hp hnonneg ha hap hmin h
    linarith only [hbound, hweight, hpos]
  omega

#print axioms shortcutStationary_minimum_residues
#print axioms harmonicResidueContrast_le_at_stationary_onset
#print axioms harmonicResidueContrast_le_at_first_stationary_image_of_mod_three_one
#print axioms harmonicResidueContrast_le_at_first_stationary_image_of_mod_eight_three
#print axioms shortcutStationary_minimum_mod_twentyFour_of_first_image_pos

end CollatzConjecture
