import Collatz.Ledger.AdjacentOddCount
import Collatz.Ledger.ShortcutEndpointPrefixScore

/-! # Finite stabilization of the rare endpoint test -/

namespace CollatzConjecture

open Filter Finset Function

/-- A bounded positive orbit's affine score eventually exceeds every real cutoff.
This applies to any positive cycle a bounded orbit might enter. -/
theorem tendsto_shortcutEndpointScore_atTop_of_bounded {n : ℕ} (hn : 0 < n)
    (hb : HasBoundedOrbit n) : Tendsto (fun m => shortcutEndpointScore m n) atTop atTop := by
  obtain ⟨B, hB⟩ := (hasBoundedOrbit_iff_shortcutBound n).1 hb
  let g := Real.log (1 + 1 / (3 * (B : ℝ)))
  have hnB : n ≤ B := by simpa using hB 0
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hn.trans_le hnB
  have hg : 0 < g := by
    dsimp [g]
    apply Real.log_pos
    linarith [one_div_pos.mpr (show 0 < 3 * (B : ℝ) by positivity)]
  have h3 : 0 < Real.log 3 := by positivity
  have hden : 0 < Real.log 3 + g := add_pos h3 hg
  let c := g * Real.log 2 / (Real.log 3 + g)
  let C := (Real.log (B : ℝ) - Real.log (n : ℝ)) * Real.log 3 / (Real.log 3 + g)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog (m : ℕ) : c * (m : ℝ) - C ≤ Real.log (shortcutEndpointScore m n) := by
    have hy : 0 < shortcutStep^[m] n := by
      obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate m n
      exact hi ▸ iterate_collatzStep_pos hn i
    have hyR : (0 : ℝ) < shortcutStep^[m] n := by exact_mod_cast hy
    have hyl : 0 ≤ Real.log (shortcutStep^[m] n : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ shortcutStep^[m] n from hy)
    have hcount : (shortcutOddCount m n : ℝ) * (Real.log 3 + g) ≤
        (m : ℝ) * Real.log 2 + (Real.log (B : ℝ) - Real.log (n : ℝ)) :=
      shortcutOddCount_upper_of_shortcutBound hn hB m
    have hcount' := mul_le_mul_of_nonneg_right ((le_div_iff₀ hden).2 hcount) h3.le
    rw [shortcutEndpointScore, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hyR.ne', Real.log_pow, Real.log_pow]
    have heq : c * (m : ℝ) - C = (m : ℝ) * Real.log 2 -
        (((m : ℝ) * Real.log 2 + (Real.log (B : ℝ) - Real.log (n : ℝ))) /
          (Real.log 3 + g)) * Real.log 3 := by
      dsimp [c, C]
      field_simp [hden.ne']
      ring
    rw [heq]
    linarith only [hcount', hyl]
  have hlinear : Tendsto (fun m : ℕ => c * (m : ℝ) - C) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hcast.eventually_ge_atTop ((x + C) / c)] with m hm
    linarith only [(div_le_iff₀ hc).1 hm]
  refine tendsto_atTop_mono (fun m => ?_) (Real.tendsto_exp_atTop.comp hlinear)
  have hy : (0 : ℝ) < shortcutStep^[m] n := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate m n
    rw [← hi]
    exact_mod_cast iterate_collatzStep_pos hn i
  have hpos : 0 < shortcutEndpointScore m n := by unfold shortcutEndpointScore; positivity
  simpa only [Function.comp_apply, Real.exp_log hpos] using Real.exp_le_exp.mpr (hlog m)

/-- If every start is bounded, the rare count at each fixed dyadic cutoff
eventually reaches zero, even if the bounded orbits enter different cycles. -/
theorem shortcutSmallEndpointCountAt_eventually_zero_of_noDivergentOrbit
    (hb : NoDivergentOrbit) (a : ℕ) : ∀ᶠ m in atTop, shortcutSmallEndpointCountAt m a = 0 := by
  have he : ∀ i ∈ range (2^a), ∀ᶠ m in atTop,
      ((2^a : ℕ) : ℝ) < shortcutEndpointScore m (i + 1) := by
    intro i _
    have hi : 0 < i + 1 := by omega
    exact (tendsto_shortcutEndpointScore_atTop_of_bounded hi (hb (i + 1) hi)).eventually_gt_atTop _
  have hf : ∀ᶠ m in atTop, ∀ i ∈ range (2^a),
      ((2^a : ℕ) : ℝ) < shortcutEndpointScore m (i + 1) := (eventually_all_finset _).2 he
  filter_upwards [hf] with m hm
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.2
  intro i hi
  obtain ⟨_, hr⟩ := Finset.mem_filter.mp hi
  have hscore := (shortcutEndpointScore_le_iff m (i + 1) (2^a)).2 hr
  have hzero : shortcutEndpointScore 0 (i + 1) = ((i + 1 : ℕ) : ℝ) := by
    simp [shortcutEndpointScore, shortcutOddCount]
  have hlow : shortcutEndpointScore 0 (i + 1) ≤ shortcutEndpointScore m (i + 1) :=
    shortcutEndpointScore_mono (i + 1) (Nat.zero_le m)
  rw [hzero] at hlow
  have hi' : i + 1 ≤ 2^a := by exact_mod_cast hlow.trans hscore
  exact (not_lt_of_ge hscore) (hm i (mem_range.mpr (by omega)))

/-- There is no divergent orbit exactly when there are zero-count certificates
at cofinally many origin cutoffs, with depth chosen separately at each cutoff. -/
theorem noDivergentOrbit_iff_cofinal_zero_smallEndpointCountAt :
    NoDivergentOrbit ↔ ∀ A : ℕ, ∃ a ≥ A, ∃ m ≥ a, shortcutSmallEndpointCountAt m a = 0 := by
  constructor
  · intro hb A
    obtain ⟨M, hM⟩ := eventually_atTop.1 (shortcutSmallEndpointCountAt_eventually_zero_of_noDivergentOrbit hb A)
    exact ⟨A, le_rfl, max M A, le_max_right _ _, hM _ (le_max_left _ _)⟩
  · intro h
    apply noDivergentOrbit_of_cofinal_smallEndpointCountAt
    intro ε hε A
    obtain ⟨a, ha, m, hm, hz⟩ := h A
    refine ⟨a, ha, m, hm, ?_⟩
    rw [hz, Nat.cast_zero]
    positivity

/-- The log-free additive error of a shortcut prefix is uniformly bounded by
the geometric sum of its possible odd corrections. -/
theorem shortcutEndpointScore_between_start_and_dyadic_error (m n : ℕ) :
    (n : ℝ) ≤ shortcutEndpointScore m n ∧
      shortcutEndpointScore m n ≤ (n : ℝ) + ((2 : ℝ)^m - 1) / 3 := by
  induction m with
  | zero => simp [shortcutEndpointScore, shortcutOddCount]
  | succ m ih =>
    rw [shortcutEndpointScore_succ, pow_succ (2 : ℝ)]
    by_cases he : Even (shortcutStep^[m] n)
    · rw [ite_eq_left he, add_zero]
      have hpow : 0 ≤ (2 : ℝ)^m := by positivity
      exact ⟨ih.1, by linarith only [ih.2, hpow]⟩
    · rw [ite_eq_right he]
      have hpow : (3 : ℝ) ≤ (3 : ℝ)^(shortcutOddCount m n + 1) := by
        simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
          (show 1 ≤ shortcutOddCount m n + 1 by omega))
      have hdiv := div_le_div_of_nonneg_left (show 0 ≤ (2 : ℝ)^m by positivity)
        (by norm_num : (0 : ℝ) < 3) hpow
      exact ⟨ih.1.trans (le_add_of_nonneg_right (by positivity)), by linarith only [ih.2, hdiv]⟩

/-- An equal-clock equal-count merger cannot move across a real gap larger than
the additive error of that clock. -/
theorem shortcut_balanced_merge_start_gap {m u v : ℕ}
    (hhit : shortcutStep^[m] u = shortcutStep^[m] v)
    (hcount : shortcutOddCount m u = shortcutOddCount m v) :
    (v : ℝ) - (u : ℝ) ≤ ((2 : ℝ)^m - 1) / 3 := by
  have hscore : shortcutEndpointScore m u = shortcutEndpointScore m v := by
    simp only [shortcutEndpointScore, hhit, hcount]
  linarith only [(shortcutEndpointScore_between_start_and_dyadic_error m v).1,
    (shortcutEndpointScore_between_start_and_dyadic_error m u).2, hscore]

#print axioms tendsto_shortcutEndpointScore_atTop_of_bounded
#print axioms shortcutSmallEndpointCountAt_eventually_zero_of_noDivergentOrbit
#print axioms noDivergentOrbit_iff_cofinal_zero_smallEndpointCountAt
#print axioms shortcutEndpointScore_between_start_and_dyadic_error
#print axioms shortcut_balanced_merge_start_gap

end CollatzConjecture
