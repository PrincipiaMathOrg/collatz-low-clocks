import Collatz.Ledger.ShortcutCriticalEntryTail

/-! # Reciprocal contributions at every cutoff of an escaping orbit -/

namespace CollatzConjecture

open Filter Function

/-- Immediately after a true shortcut last exit, the first state is odd, prime to three,
and at most `(3 * R + 1) / 2`. Every later shortcut state stays above the cutoff. -/
theorem exists_odd_unit_after_shortcut_last_exit {a R : ℕ} (hR : 0 < R) (ha : a ≤ R)
    (hu : HasUnboundedOrbit a) : ∃ j : ℕ,
      Odd (shortcutStep^[j] a) ∧ ¬3 ∣ shortcutStep^[j] a ∧
        2 * shortcutStep^[j] a ≤ 3 * R + 1 ∧
        ∀ i ≥ j, R < shortcutStep^[i] a := by
  have hu' : ∀ B, ∃ i, B < shortcutStep^[i] a := by
    by_contra! h
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit a).1 hu
      ((hasBoundedOrbit_iff_shortcutBound a).2 h)
  obtain ⟨j, hj, hlast⟩ := exists_last_visit_of_unbounded ha hu'
  let x := shortcutStep^[j] a
  have hx : x ≤ R := hj
  have hb : R < shortcutStep x := by
    simpa only [iterate_succ_apply'] using hlast (j + 1) (by omega)
  have hc : R < shortcutStep (shortcutStep x) := by
    simpa only [show j + 2 = (j + 1) + 1 by omega, iterate_succ_apply'] using
      hlast (j + 2) (by omega)
  have hxo : ¬Even x := by
    intro he
    rw [shortcutStep, ite_eq_left he] at hb
    omega
  have hbnd : 2 * shortcutStep x ≤ 3 * R + 1 := by
    rw [shortcutStep, ite_eq_right hxo]
    omega
  have hbo : Odd (shortcutStep x) := by
    apply Nat.not_even_iff_odd.1
    intro he
    rw [shortcutStep, ite_eq_left he] at hc
    omega
  have hunit : ¬3 ∣ shortcutStep x := by
    have heq : 2 * shortcutStep x = 3 * x + 1 := by
      rw [shortcutStep, ite_eq_right hxo]
      have hxodd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hxo)
      omega
    rintro ⟨m, hm⟩
    omega
  exact ⟨j + 1, by simpa only [iterate_succ_apply'] using hbo,
    by simpa only [iterate_succ_apply'] using hunit,
    by simpa only [iterate_succ_apply'] using hbnd,
    fun i hi => hlast i (by omega)⟩

/-- The size and tail properties of the first odd state after the last exit. -/
theorem exists_odd_after_shortcut_last_exit {a R : ℕ} (hR : 0 < R) (ha : a ≤ R)
    (hu : HasUnboundedOrbit a) : ∃ j : ℕ,
      Odd (shortcutStep^[j] a) ∧ 2 * shortcutStep^[j] a ≤ 3 * R + 1 ∧
        ∀ i ≥ j, R < shortcutStep^[i] a := by
  obtain ⟨j, hodd, _, hbound, htail⟩ := exists_odd_unit_after_shortcut_last_exit hR ha hu
  exact ⟨j, hodd, hbound, htail⟩

/-- At every sufficiently large cutoff on an escaping orbit, one odd source just above the
cutoff contributes at least `y / (2 * R)` by an actual high path to arbitrarily large odd `y`. -/
theorem exists_reciprocal_high_prefix_of_unbounded {a : ℕ} (hu : HasUnboundedOrbit a) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∃ b : ℕ, Odd b ∧ 2 * b ≤ 3 * R + 1 ∧
      ∀ Y : ℕ, ∃ j : ℕ, Odd (shortcutStep^[j] b) ∧ Y < shortcutStep^[j] b ∧
        (∀ i ≤ j, R < shortcutStep^[i] b) ∧
        (shortcutStep^[j] b : ℝ) / (2 * (R : ℝ)) ≤
          (3 : ℝ)^shortcutOddCount j b / (2 : ℝ)^j := by
  let C : ℝ := 300 * (99 / 50 : ℝ)^10
  have hlim : Tendsto (fun d : ℕ => C * (99 / 100 : ℝ)^d) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 99 / 100)
        (by norm_num : (99 / 100 : ℝ) < 1)).const_mul C
  have hlog : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨d, hd⟩ := (eventually_atTop.1 (hlim.eventually (gt_mem_nhds hlog)))
  refine ⟨max (max a 3) (2^d), ?_⟩
  intro R hR
  have haR : a ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR3 : 3 ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hdR : 2^d ≤ R := (le_max_right _ _).trans hR
  obtain ⟨i, hOdd, hiB, hiHigh⟩ := exists_odd_after_shortcut_last_exit (by omega) haR hu
  let b := shortcutStep^[i] a
  have hHigh (j : ℕ) : R < shortcutStep^[j] b := by
    change R < shortcutStep^[j] (shortcutStep^[i] a)
    rw [← iterate_add_apply]
    exact hiHigh (j + i) (by omega)
  have hbu : HasUnboundedOrbit b := by
    obtain ⟨t, ht⟩ := exists_collatzIterate_eq_shortcutIterate i a
    change HasUnboundedOrbit (shortcutStep^[i] a)
    rw [← ht]
    exact hasUnboundedOrbit_iterate hu t
  refine ⟨b, hOdd, hiB, ?_⟩
  intro Y
  obtain ⟨j, hjo, _, hhigh⟩ := exists_odd_after_shortcut_last_exit
    (show 0 < max (max Y b) 1 by omega) (by omega : b ≤ max (max Y b) 1) hbu
  refine ⟨j, hjo, (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt (hhigh j le_rfl)),
    fun i _ => hHigh i, ?_⟩
  let c := ∑ t ∈ Finset.range j, shortcutLogCorrection (shortcutStep^[t] b)
  have hcorr : c ≤ Real.log (6 / 5 : ℝ) :=
    (shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower hOdd.pos hbu
      (fun t _ => hdR.trans (hHigh t).le)).trans (hd d le_rfl).le
  have hcExp : Real.exp c ≤ (6 / 5 : ℝ) := by
    rw [← Real.exp_log (show (0 : ℝ) < 6 / 5 by norm_num)]
    exact Real.exp_le_exp.mpr hcorr
  have hbR : (b : ℝ) ≤ (5 / 3 : ℝ) * (R : ℝ) := by
    have hb2 : 2 * (b : ℝ) ≤ 3 * (R : ℝ) + 1 := by exact_mod_cast hiB
    have hR3R : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
    linarith
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  let s : ℝ := (3 : ℝ)^shortcutOddCount j b / (2 : ℝ)^j
  apply (div_le_iff₀ (by positivity : 0 < 2 * (R : ℝ))).2
  calc
    _ = (b : ℝ) * s * Real.exp c := shortcutHeight_eq_coefficient_mul_exp hOdd.pos j
    _ = s * ((b : ℝ) * Real.exp c) := by ring
    _ ≤ s * (((5 / 3 : ℝ) * (R : ℝ)) * (6 / 5 : ℝ)) := by gcongr
    _ = _ := by ring

/-- A reciprocal bound strictly below the contribution of one late high path would rule
out escape. It suffices at cofinally many lower cutoffs and allows arbitrary transit time. -/
theorem noDivergentOrbit_of_small_high_prefix_weight
    (hsmall : ∀ R₀ : ℕ, ∃ R ≥ R₀, ∃ Y : ℕ, ∀ b j : ℕ,
      Odd b → 2 * b ≤ 3 * R + 1 → Odd (shortcutStep^[j] b) → Y < shortcutStep^[j] b →
      (∀ i ≤ j, R < shortcutStep^[i] b) →
      (3 : ℝ)^shortcutOddCount j b / (2 : ℝ)^j <
        (shortcutStep^[j] b : ℝ) / (2 * (R : ℝ))) : NoDivergentOrbit := by
  intro a _
  by_contra hb
  obtain ⟨R₀, hlarge⟩ := exists_reciprocal_high_prefix_of_unbounded
    ((hasUnboundedOrbit_iff_not_hasBoundedOrbit a).2 hb)
  obtain ⟨R, hR, Y, hbound⟩ := hsmall R₀
  obtain ⟨b, hbo, hbnd, hhigh⟩ := hlarge R hR
  obtain ⟨j, hjo, hY, hpath, hweight⟩ := hhigh Y
  exact (not_lt_of_ge hweight) (hbound b j hbo hbnd hjo hY hpath)

#print axioms shortcutHeight_eq_coefficient_mul_exp
#print axioms exists_odd_after_shortcut_last_exit
#print axioms exists_reciprocal_high_prefix_of_unbounded
#print axioms noDivergentOrbit_of_small_high_prefix_weight

end CollatzConjecture
