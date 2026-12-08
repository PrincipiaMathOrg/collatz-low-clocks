import Collatz.Ledger.ReturnBypassLabels

/-! # Short unit ancestors with expanding shortcut slope -/

namespace CollatzConjecture

open Function

private theorem twice_shortcutStep_of_odd_for_ancestor {u : ℕ} (hu : Odd u) :
    2 * shortcutStep u = 3 * u + 1 := by
  have hu_mod := Nat.odd_iff.mp hu
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hu)]
  omega

private theorem twice_shortcutStep_of_even_for_ancestor {u : ℕ} (hu : Even u) :
    2 * shortcutStep u = u := by
  have hu_mod := Nat.even_iff.mp hu
  rw [shortcutStep, ite_eq_left hu]
  omega

private theorem shortcutStep_double_for_ancestor (z : ℕ) : shortcutStep (2 * z) = z := by
  have h := twice_shortcutStep_of_even_for_ancestor (even_two_mul z)
  omega

private theorem shortcutStep_unit_of_odd_for_ancestor {u : ℕ} (hu : Odd u) :
    ¬ 3 ∣ shortcutStep u := by
  have ha := twice_shortcutStep_of_odd_for_ancestor hu
  rintro ⟨k, hk⟩
  omega

private theorem shortcutStep_preserves_unit_for_ancestor {u : ℕ} (hu : ¬ 3 ∣ u) :
    ¬ 3 ∣ shortcutStep u := by
  by_cases he : Even u
  · have ha := twice_shortcutStep_of_even_for_ancestor he
    rintro ⟨k, hk⟩
    exact hu ⟨2 * k, by omega⟩
  · exact shortcutStep_unit_of_odd_for_ancestor (Nat.not_even_iff_odd.mp he)

private theorem mod_nine_of_odd_unit_parent {u z : ℕ} (hu : Odd u) (hunit : ¬ 3 ∣ u)
    (hz : shortcutStep u = z) : z % 9 = 2 ∨ z % 9 = 8 := by
  have ha := twice_shortcutStep_of_odd_for_ancestor hu
  have hm : u % 3 ≠ 0 := fun hm => hunit (Nat.dvd_of_mod_eq_zero hm)
  omega

/-- The two unit parent classes modulo nine give an actual one-clock
ancestor with multiplier `3/2`. -/
theorem shortcut_expanding_unit_ancestor_one_of_mod_nine {z : ℕ}
    (hz : z % 9 = 2 ∨ z % 9 = 8) :
    ∃ u, Odd u ∧ ¬ 3 ∣ u ∧ shortcutStep^[1] u = z ∧
      2 ^ 1 < 3 ^ shortcutOddCount 1 u := by
  obtain ⟨_, hu, hunit, hstep⟩ := shortcut_odd_unit_parent_of_mod_nine hz
  refine ⟨_, hu, hunit, by simpa only [iterate_one] using hstep, ?_⟩
  simp [shortcutOddCount, Nat.not_even_iff_odd.mpr hu]

/-- The inverse exponents `2,1` produce an actual three-clock ancestor
at these two residues. The forward shortcut inputs are odd, odd, even. -/
theorem shortcut_expanding_unit_ancestor_three_of_mod_twentySeven {z : ℕ}
    (hz : z % 27 = 13 ∨ z % 27 = 22) :
    ∃ u, Odd u ∧ ¬ 3 ∣ u ∧ shortcutStep^[3] u = z ∧
      shortcutOddCount 3 u = 2 := by
  let v := (4 * z - 1) / 3
  have hV : 3 * v + 1 = 4 * z := by dsimp [v]; omega
  have hv_odd : Odd v := Nat.odd_iff.mpr (by omega)
  have hv_mod : v % 9 = 2 ∨ v % 9 = 8 := by omega
  have hv : shortcutStep v = 2 * z := by
    have hv_affine := twice_shortcutStep_of_odd_for_ancestor hv_odd
    omega
  have heven : Even (2 * z) := even_two_mul z
  obtain ⟨_, hu, hunit, huv⟩ := shortcut_odd_unit_parent_of_mod_nine hv_mod
  refine ⟨_, hu, hunit, ?_, ?_⟩
  · change shortcutStep (shortcutStep (shortcutStep ((2 * v - 1) / 3))) = z
    rw [huv, hv, shortcutStep_double_for_ancestor]
  · simp [shortcutOddCount, huv, hv, Nat.not_even_iff_odd.mpr hu,
      Nat.not_even_iff_odd.mpr hv_odd, heven]

/-- The inverse exponents `2,2,1,1` give an expanding unit ancestor in
two additional classes modulo `243`. -/
theorem shortcut_expanding_unit_ancestor_six_of_mod_twoFortyThree {z : ℕ}
    (hz : z % 243 = 10 ∨ z % 243 = 91) :
    ∃ u, Odd u ∧ ¬ 3 ∣ u ∧ shortcutStep^[6] u = z ∧ shortcutOddCount 6 u = 4 := by
  let a := (4 * z - 1) / 3
  let b := (16 * z - 7) / 9
  let c := (32 * z - 23) / 27
  have ha_eq : 3 * a + 1 = 4 * z := by dsimp [a]; omega
  have hb_eq : 3 * b + 1 = 4 * a := by dsimp [a, b]; omega
  have hc_eq : 3 * c + 1 = 2 * b := by dsimp [b, c]; omega
  have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
  have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
  have hc_odd : Odd c := Nat.odd_iff.mpr (by omega)
  have hc_mod : c % 9 = 2 ∨ c % 9 = 8 := by dsimp [c]; omega
  have ha : shortcutStep a = 2 * z := by
    have h := twice_shortcutStep_of_odd_for_ancestor ha_odd
    omega
  have hb : shortcutStep b = 2 * a := by
    have h := twice_shortcutStep_of_odd_for_ancestor hb_odd
    omega
  have hc : shortcutStep c = b := by
    have h := twice_shortcutStep_of_odd_for_ancestor hc_odd
    omega
  obtain ⟨_, hu, hunit, huc⟩ := shortcut_odd_unit_parent_of_mod_nine hc_mod
  let u := (2 * c - 1) / 3
  change Odd u at hu
  change shortcutStep u = c at huc
  refine ⟨u, hu, hunit, ?_, ?_⟩
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep u))))) = z
    rw [huc, hc, hb, shortcutStep_double_for_ancestor, ha, shortcutStep_double_for_ancestor]
  · simp [shortcutOddCount, huc, hc, hb, ha, shortcutStep_double_for_ancestor,
      Nat.not_even_iff_odd.mpr hu, Nat.not_even_iff_odd.mpr ha_odd,
      Nat.not_even_iff_odd.mpr hb_odd, Nat.not_even_iff_odd.mpr hc_odd]

/-- These are exactly the terminal residues of expanding unit ancestors
that use at most three shortcut clocks. -/
theorem shortcut_expanding_unit_ancestor_at_most_three_iff (z : ℕ) :
    (∃ t ≤ 3, ∃ u, Odd u ∧ ¬ 3 ∣ u ∧ shortcutStep^[t] u = z ∧
      2 ^ t < 3 ^ shortcutOddCount t u) ↔
      ((z % 9 = 2 ∨ z % 9 = 8) ∨ (z % 27 = 13 ∨ z % 27 = 22)) := by
  constructor
  · rintro ⟨t, ht, u, hu, hunit, hterm, hgain⟩
    have hnu := Nat.not_even_iff_odd.mpr hu
    let v := shortcutStep u
    let w := shortcutStep v
    have hvunit : ¬ 3 ∣ v := shortcutStep_unit_of_odd_for_ancestor hu
    have hwunit : ¬ 3 ∣ w := shortcutStep_preserves_unit_for_ancestor hvunit
    interval_cases t
    · simp [shortcutOddCount] at hgain
    · exact Or.inl (mod_nine_of_odd_unit_parent hu hunit (by simpa only [iterate_one] using hterm))
    · change shortcutStep v = z at hterm
      by_cases hve : Even v
      · have hc : shortcutOddCount 2 u = 1 := by
          simp [shortcutOddCount, hnu, show shortcutStep u = v from rfl, hve]
        norm_num [hc] at hgain
      · exact Or.inl (mod_nine_of_odd_unit_parent (Nat.not_even_iff_odd.mp hve) hvunit hterm)
    · change shortcutStep w = z at hterm
      by_cases hwe : Even w
      · by_cases hve : Even v
        · have hc : shortcutOddCount 3 u = 1 := by
            simp [shortcutOddCount, hnu, show shortcutStep u = v from rfl,
              show shortcutStep v = w from rfl, hve, hwe]
          norm_num [hc] at hgain
        · have hu_affine := twice_shortcutStep_of_odd_for_ancestor hu
          change 2 * v = 3 * u + 1 at hu_affine
          have hv_affine := twice_shortcutStep_of_odd_for_ancestor (Nat.not_even_iff_odd.mp hve)
          change 2 * w = 3 * v + 1 at hv_affine
          have hw_affine := twice_shortcutStep_of_even_for_ancestor hwe
          rw [hterm] at hw_affine
          have hu_mod : u % 3 ≠ 0 := fun hm => hunit (Nat.dvd_of_mod_eq_zero hm)
          exact Or.inr (by omega)
      · exact Or.inl (mod_nine_of_odd_unit_parent (Nat.not_even_iff_odd.mp hwe) hwunit hterm)
  · rintro (hmod | hmod)
    · exact ⟨1, by decide, shortcut_expanding_unit_ancestor_one_of_mod_nine hmod⟩
    · obtain ⟨u, hu, hunit, hclock, hcount⟩ :=
        shortcut_expanding_unit_ancestor_three_of_mod_twentySeven hmod
      exact ⟨3, le_rfl, u, hu, hunit, hclock, by norm_num [hcount]⟩

/-- A state without an expanding odd unit ancestor avoids all these
explicit classes. The extra classes modulo `243` need six clocks. -/
theorem minimumScoreInverseResidues_of_no_expanding_unit_ancestor {z : ℕ}
    (hno : ∀ t u : ℕ, Odd u → ¬ 3 ∣ u → shortcutStep^[t] u = z →
      3 ^ shortcutOddCount t u ≤ 2 ^ t) :
    ¬ ((z % 9 = 2 ∨ z % 9 = 8) ∨ (z % 27 = 13 ∨ z % 27 = 22) ∨
      (z % 243 = 10 ∨ z % 243 = 91)) := by
  intro hmod
  rcases hmod with hmod | hmod | hmod
  · obtain ⟨u, hu, hunit, hterm, hgain⟩ := shortcut_expanding_unit_ancestor_one_of_mod_nine hmod
    exact (Nat.not_lt_of_ge (hno 1 u hu hunit hterm)) hgain
  · obtain ⟨u, hu, hunit, hterm, hcount⟩ :=
      shortcut_expanding_unit_ancestor_three_of_mod_twentySeven hmod
    have h := hno 3 u hu hunit hterm
    norm_num [hcount] at h
  · obtain ⟨u, hu, hunit, hterm, hcount⟩ :=
      shortcut_expanding_unit_ancestor_six_of_mod_twoFortyThree hmod
    have h := hno 6 u hu hunit hterm
    norm_num [hcount] at h

/-- A positive start whose inverse word has weight greater than one is
strictly below its target even before accounting for affine corrections. -/
theorem shortcut_expanding_ancestor_lt {t u z : ℕ} (hu : 0 < u)
    (hterm : shortcutStep^[t] u = z) (hgain : 2 ^ t < 3 ^ shortcutOddCount t u) :
    u < z := by
  have hbound := shortcutSlope_mul_le_shortcutIterate t u
  rw [shortcutSlope_eq_three_pow, hterm] at hbound
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right hgain hu).trans_le hbound)

private theorem shortcutIterate_one_values_for_ancestor (t : ℕ) :
    shortcutStep^[t] 1 = 1 ∨ shortcutStep^[t] 1 = 2 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h
    · rw [h]
      exact Or.inr (by decide)
    · rw [h]
      exact Or.inl (by decide)

/-- The terminating odd unit `5` has no expanding odd unit ancestor at
any clock. Exclusion of all odd units above one cannot follow from this
inverse condition alone. -/
theorem five_has_no_shortcut_expanding_unit_ancestor (t u : ℕ) (hu : Odd u)
    (hunit : ¬ 3 ∣ u) (hterm : shortcutStep^[t] u = 5) :
    3 ^ shortcutOddCount t u ≤ 2 ^ t := by
  by_contra! hgain
  have hsmall := shortcut_expanding_ancestor_lt hu.pos hterm hgain
  have hmod := Nat.odd_iff.mp hu
  have hne : u ≠ 3 := by
    intro h
    subst u
    exact hunit (by decide)
  have hone : u = 1 := by omega
  rw [hone] at hterm
  rcases shortcutIterate_one_values_for_ancestor t with h | h <;> omega

end CollatzConjecture
