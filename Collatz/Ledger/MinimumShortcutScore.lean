import Collatz.Ledger.HighInverseEscapeCriterion
import Collatz.Ledger.InfiniteCoefficientStopping
import Collatz.Ledger.MinimumScoreInverseResidues
import Collatz.Ledger.ShortcutSurvivalConvexContrast

/-! # Least eventual endpoint scores on unbounded unit starts -/

namespace CollatzConjecture

open Finset Function Set

/-- The supremum of the prefix scores. This is finite on an unbounded positive orbit. -/
noncomputable def shortcutLimitScore (n : ℕ) : ℝ :=
  sSup (Set.range fun m : ℕ => shortcutEndpointScore m n)

private theorem shortcut_unit_iterate {n : ℕ} (hn : ¬3 ∣ n) (j : ℕ) :
    ¬3 ∣ shortcutStep^[j] n := by
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    rw [iterate_succ_apply']
    let y := shortcutStep^[j] n
    change ¬3 ∣ shortcutStep y
    change ¬3 ∣ y at ih
    rw [Nat.dvd_iff_mod_eq_zero] at ih ⊢
    by_cases he : Even y
    · rw [shortcutStep, ite_eq_left he]
      rw [Nat.even_iff] at he
      omega
    · rw [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega

private theorem unbounded_shortcut_iterate_iff {n : ℕ} (j : ℕ) :
    HasUnboundedOrbit (shortcutStep^[j] n) ↔ HasUnboundedOrbit n := by
  have h := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := j) (u := 0) (n := n)
    (r := shortcutStep^[j] n) (by simp)
  simpa only [hasUnboundedOrbit_iff_not_hasBoundedOrbit] using not_congr h.symm

private theorem shortcut_positive_iterate {n : ℕ} (hn : 0 < n) (j : ℕ) :
    0 < shortcutStep^[j] n := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
  exact hi ▸ iterate_collatzStep_pos hn i

/-- The reciprocal-packing survival floor gives a finite eventual score on escape. -/
theorem bddAbove_shortcutEndpointScore_of_unbounded {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) : BddAbove (Set.range fun m : ℕ => shortcutEndpointScore m n) := by
  obtain ⟨c, hc, hfloor⟩ := shortcutSurvival_uniform_floor_of_unbounded
  refine ⟨(n : ℝ) / c, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hyR : (0 : ℝ) < shortcutStep^[m] n := by exact_mod_cast shortcut_positive_iterate hn m
  have hm : 0 < shortcutEndpointScore m n := by
    unfold shortcutEndpointScore
    positivity
  have hquot := div_le_div_of_nonneg_right (hfloor m n hn hu) hnR.le
  rw [shortcutSurvival_div_eq_endpointScore_inv m hn, div_le_iff₀ hnR] at hquot
  apply (le_div_iff₀ hc).2
  calc
    shortcutEndpointScore m n * c = c * shortcutEndpointScore m n := mul_comm _ _
    _ ≤ ((shortcutEndpointScore m n)⁻¹ * (n : ℝ)) * shortcutEndpointScore m n :=
      mul_le_mul_of_nonneg_right hquot hm.le
    _ = (n : ℝ) := by field_simp

/-- The eventual score of an unbounded positive start is at least its integer label. -/
theorem shortcutLimitScore_ge_start {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    (n : ℝ) ≤ shortcutLimitScore n := by
  have he := le_csSup (bddAbove_shortcutEndpointScore_of_unbounded hn hu)
    (Set.mem_range_self (f := fun m : ℕ => shortcutEndpointScore m n) 0)
  simpa [shortcutLimitScore, shortcutEndpointScore, shortcutOddCount] using he

/-- The eventual score transports exactly by the inverse coefficient of any
finite prefix on an escaping orbit. -/
theorem shortcutLimitScore_iterate {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) (t : ℕ) :
    shortcutLimitScore n = ((2 : ℝ)^t / (3 : ℝ)^shortcutOddCount t n) *
      shortcutLimitScore (shortcutStep^[t] n) := by
  let a : ℝ := (2 : ℝ)^t / (3 : ℝ)^shortcutOddCount t n
  let y := shortcutStep^[t] n
  change shortcutLimitScore n = a * shortcutLimitScore y
  have ha : 0 < a := by dsimp [a]; positivity
  have hny := bddAbove_shortcutEndpointScore_of_unbounded (shortcut_positive_iterate hn t)
    ((unbounded_shortcut_iterate_iff t).2 hu)
  have hnn := bddAbove_shortcutEndpointScore_of_unbounded hn hu
  have htail (m : ℕ) : shortcutEndpointScore (t + m) n = a * shortcutEndpointScore m y :=
    shortcutEndpointScore_add t m n
  unfold shortcutLimitScore
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m, rfl⟩
    refine (shortcutEndpointScore_mono n (show m ≤ t + m by omega)).trans ?_
    change shortcutEndpointScore (t + m) n ≤ a * sSup (Set.range fun m => shortcutEndpointScore m y)
    rw [htail]
    exact mul_le_mul_of_nonneg_left (le_csSup hny (Set.mem_range_self m)) ha.le
  · rw [mul_comm, ← le_div_iff₀ ha]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m, rfl⟩
    apply (le_div_iff₀ ha).2
    rw [mul_comm, ← htail]
    exact le_csSup hnn (Set.mem_range_self (t + m))

/-- In the presence of escape, a least eventual score among positive unbounded
units is attained at a positive odd unit. -/
theorem exists_odd_unit_minimizing_shortcutLimitScore {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) : ∃ y : ℕ, Odd y ∧ ¬3 ∣ y ∧ HasUnboundedOrbit y ∧
      ∀ v, 0 < v → ¬3 ∣ v → HasUnboundedOrbit v → shortcutLimitScore y ≤ shortcutLimitScore v := by
  obtain ⟨j, ho, hj, _, _⟩ := exists_odd_unit_after_shortcut_last_exit hn (le_refl n) hu
  let a := shortcutStep^[j] n
  have hau : HasUnboundedOrbit a := (unbounded_shortcut_iterate_iff j).2 hu
  have ha : 0 < a := ho.pos
  obtain ⟨B, hB⟩ := exists_nat_gt (shortcutLimitScore a)
  classical
  let S := (range (B + 1)).filter (fun v => 0 < v ∧ ¬3 ∣ v ∧ HasUnboundedOrbit v)
  have hsmall : a ≤ B := by exact_mod_cast ((shortcutLimitScore_ge_start ha hau).trans hB.le)
  have haS : a ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), ha, hj, hau⟩
  obtain ⟨y, hyS, hmin⟩ := Finset.exists_min_image S shortcutLimitScore ⟨a, haS⟩
  obtain ⟨_, hy, hyunit, hyu⟩ := mem_filter.mp hyS
  have hglobal (v : ℕ) (hv : 0 < v) (hvunit : ¬3 ∣ v) (hvu : HasUnboundedOrbit v) :
      shortcutLimitScore y ≤ shortcutLimitScore v := by
    by_cases hvB : v ≤ B
    · exact hmin v (mem_filter.mpr ⟨mem_range.mpr (by omega), hv, hvunit, hvu⟩)
    · have hvR : (B : ℝ) ≤ v := by exact_mod_cast (lt_of_not_ge hvB).le
      exact (hmin a haS).trans (hB.le.trans (hvR.trans (shortcutLimitScore_ge_start hv hvu)))
  refine ⟨y, Nat.not_even_iff_odd.mp ?_, hyunit, hyu, hglobal⟩
  intro he
  let v := shortcutStep^[1] y
  have hv := shortcut_positive_iterate hy 1
  have hvu := (unbounded_shortcut_iterate_iff 1).2 hyu
  have heq : shortcutLimitScore y = 2 * shortcutLimitScore v := by
    simpa [shortcutOddCount, he, v] using shortcutLimitScore_iterate hy hyu 1
  have hvpos : 0 < shortcutLimitScore v :=
    lt_of_lt_of_le (by exact_mod_cast hv : (0 : ℝ) < v) (shortcutLimitScore_ge_start hv hvu)
  linarith only [heq, hvpos, hglobal v hv (shortcut_unit_iterate hyunit 1) hvu]

/-- Escape gives an odd unit with noncontracting forward prefixes and no
expanding incoming prefix from any positive unit. -/
theorem exists_unit_critical_in_both_directions_of_unbounded {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) : ∃ y : ℕ, Odd y ∧ ¬3 ∣ y ∧
      (∀ t, 2^t ≤ 3^shortcutOddCount t y) ∧
      ∀ u t, 0 < u → ¬3 ∣ u → shortcutStep^[t] u = y → 3^shortcutOddCount t u ≤ 2^t := by
  obtain ⟨y, hyo, hyunit, hyu, hmin⟩ := exists_odd_unit_minimizing_shortcutLimitScore hn hu
  refine ⟨y, hyo, hyunit, ?_, ?_⟩
  · intro t
    let z := shortcutStep^[t] y
    have hz := shortcut_positive_iterate hyo.pos t
    have hzu := (unbounded_shortcut_iterate_iff t).2 hyu
    have hzscore : 0 < shortcutLimitScore z :=
      lt_of_lt_of_le (by exact_mod_cast hz : (0 : ℝ) < z) (shortcutLimitScore_ge_start hz hzu)
    have hm := hmin z hz (shortcut_unit_iterate hyunit t) hzu
    rw [shortcutLimitScore_iterate hyo.pos hyu t] at hm
    change ((2 : ℝ)^t / (3 : ℝ)^shortcutOddCount t y) * shortcutLimitScore z ≤ shortcutLimitScore z at hm
    have hm' : (2 : ℝ)^t / (3 : ℝ)^shortcutOddCount t y ≤ 1 :=
      le_of_mul_le_mul_right (show _ ≤ 1 * shortcutLimitScore z by simpa using hm) hzscore
    exact_mod_cast (div_le_one (by positivity : (0 : ℝ) < 3^shortcutOddCount t y)).1 hm'
  · intro u t hp hunit hhit
    have huu := (unbounded_shortcut_iterate_iff t).1 (hhit.symm ▸ hyu)
    have hyscore : 0 < shortcutLimitScore y :=
      lt_of_lt_of_le (by exact_mod_cast hyo.pos : (0 : ℝ) < y) (shortcutLimitScore_ge_start hyo.pos hyu)
    have hm := hmin u hp hunit huu
    rw [shortcutLimitScore_iterate hp huu t, hhit] at hm
    have hm' : 1 ≤ (2 : ℝ)^t / (3 : ℝ)^shortcutOddCount t u :=
      le_of_mul_le_mul_right (show 1 * shortcutLimitScore y ≤ _ by simpa using hm) hyscore
    exact_mod_cast (one_le_div (by positivity : (0 : ℝ) < 3^shortcutOddCount t u)).1 hm'

/-- A simultaneous critical unit obeys the forward parity gate and all the
certified short inverse exclusions at the same label. -/
theorem exists_critical_unit_surviving_short_residue_tests_of_unbounded {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) : ∃ y : ℕ, y % 4 = 3 ∧ ¬3 ∣ y ∧
      (∀ t, 2^t ≤ 3^shortcutOddCount t y) ∧
      ¬ ((y % 9 = 2 ∨ y % 9 = 8) ∨ (y % 27 = 13 ∨ y % 27 = 22) ∨
        (y % 243 = 10 ∨ y % 243 = 91)) := by
  obtain ⟨y, hyo, hyunit, hforward, hinverse⟩ := exists_unit_critical_in_both_directions_of_unbounded hn hu
  have hy4 : y % 4 = 3 := by
    by_contra h4
    have he := Nat.not_even_iff_odd.mpr hyo
    have hstep : Even (shortcutStep y) := by
      rw [shortcutStep, ite_eq_right he, Nat.even_iff]
      have hodd := Nat.odd_iff.mp hyo
      omega
    have ht := hforward 2
    norm_num [shortcutOddCount, he, hstep] at ht
  exact ⟨y, hy4, hyunit, hforward, minimumScoreInverseResidues_of_no_expanding_unit_ancestor
    (fun t u hou huunit hhit => hinverse u t hou.pos huunit hhit)⟩

/-- If no unit ancestor increases the inverse gain past one, an arbitrary
positive ancestor has gain at most three halves. Its first odd step enters the units. -/
theorem shortcut_inverse_gain_le_three_halves_of_unit_bound {y : ℕ}
    (hunit_bound : ∀ u t, 0 < u → ¬3 ∣ u → shortcutStep^[t] u = y → 3^shortcutOddCount t u ≤ 2^t)
    {u t : ℕ} (hu : 0 < u) (hhit : shortcutStep^[t] u = y) :
    2 * 3^shortcutOddCount t u ≤ 3 * 2^t := by
  induction t generalizing u with
  | zero => norm_num [shortcutOddCount]
  | succ t ih =>
    rw [iterate_succ_apply] at hhit
    have hv : 0 < shortcutStep u := by simpa using shortcut_positive_iterate hu 1
    rw [shortcutOddCount, pow_succ (2 : ℕ)]
    by_cases he : Even u
    · rw [ite_eq_left he, add_zero]
      have h := ih hv hhit
      omega
    · rw [ite_eq_right he, pow_succ (3 : ℕ)]
      have hvunit : ¬3 ∣ shortcutStep u := by
        rw [shortcutStep, ite_eq_right he, Nat.dvd_iff_mod_eq_zero]
        rw [Nat.even_iff] at he
        omega
      have h := hunit_bound _ _ hv hvunit hhit
      omega

/-- Ruling out simultaneous forward and inverse criticality on units is
equivalent to excluding every divergent orbit. -/
theorem noDivergentOrbit_iff_inverse_gain_at_forward_critical_units :
    NoDivergentOrbit ↔ ∀ y : ℕ, Odd y → ¬3 ∣ y → (∀ t, 2^t ≤ 3^shortcutOddCount t y) →
      ∃ u t, 0 < u ∧ ¬3 ∣ u ∧ shortcutStep^[t] u = y ∧ 2^t < 3^shortcutOddCount t u := by
  constructor
  · intro hb y hyo _ hcritical
    obtain ⟨t, ht⟩ := (noDivergentOrbit_iff_finite_coefficientStopping.1 hb) y hyo.pos
    rw [shortcutSlope_eq_three_pow] at ht
    exact (not_lt_of_ge (hcritical t) ht).elim
  · intro h n hn
    change HasBoundedOrbit n
    by_contra hnb
    have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
    obtain ⟨y, hyo, hyunit, hforward, hinverse⟩ := exists_unit_critical_in_both_directions_of_unbounded hn hu
    obtain ⟨u, t, hp, hunit, hhit, hgain⟩ := h y hyo hyunit hforward
    exact (not_lt_of_ge (hinverse u t hp hunit hhit)) hgain

#print axioms bddAbove_shortcutEndpointScore_of_unbounded
#print axioms shortcutLimitScore_ge_start
#print axioms shortcutLimitScore_iterate
#print axioms exists_odd_unit_minimizing_shortcutLimitScore
#print axioms exists_unit_critical_in_both_directions_of_unbounded
#print axioms exists_critical_unit_surviving_short_residue_tests_of_unbounded
#print axioms shortcut_inverse_gain_le_three_halves_of_unit_bound
#print axioms noDivergentOrbit_iff_inverse_gain_at_forward_critical_units

end CollatzConjecture
