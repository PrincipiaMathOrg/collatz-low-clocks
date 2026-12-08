import Collatz.Ledger.ShortcutPoweredSurvival
import Collatz.Ledger.ShortcutSignedEndpoint

/-! # A one-sided logarithmic height bound for the signed endpoint sum -/

namespace CollatzConjecture

open Filter Finset Function

private noncomputable def shortcutLogHeightPotential (n : ℕ) : ℝ :=
  Real.log (n : ℝ) + 4 / 3

private theorem shortcutLogCorrection_le_survival_loss {n : ℕ} (hn : 0 < n) :
    shortcutLogCorrection n ≤ (4 / 3 : ℝ) * (1 - shortcutSurvival 1 n) := by
  by_cases he : Even n
  · simp [shortcutLogCorrection, shortcutSurvival, shortcutPrefixCorrection, he]
  · have ho := Nat.not_even_iff_odd.mp he
    have hy : 2 * shortcutStep n = 3 * n + 1 := by
      rw [shortcutStep, ite_eq_right he]
      have hm := Nat.odd_iff.mp ho
      omega
    have hyR : 2 * (shortcutStep n : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast hy
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 0 < 3 * (n : ℝ) := by linarith
    have h4 : 0 < 3 * (n : ℝ) + 1 := by linarith
    rw [shortcutSurvival_one_eq_odd_image_factor ho, hyR, sub_sub_cancel, mul_one_div]
    refine (shortcutLogCorrection_le n).trans ?_
    rw [div_le_div_iff₀ h3 h4]
    linarith

/-- The logarithmic height, shifted by a constant and damped by survival,
grows by at most the centered parity increment minus the drift. -/
private theorem shortcutLogHeightPotential_step {n : ℕ} (hn : 0 < n) :
    shortcutSurvival 1 n * shortcutLogHeightPotential (shortcutStep n) -
      shortcutLogHeightPotential n ≤
    Real.log 3 * (if Even n then -(1 / 2 : ℝ) else 1 / 2) -
      (Real.log 2 - Real.log 3 / 2) := by
  have hnext : 0 < shortcutStep n := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate 1 n
    have h := iterate_collatzStep_pos hn i
    simpa [hi] using h
  have hnextR : (1 : ℝ) ≤ shortcutStep n := by exact_mod_cast hnext
  have hpot : (4 / 3 : ℝ) ≤ shortcutLogHeightPotential (shortcutStep n) := by
    unfold shortcutLogHeightPotential
    linarith only [Real.log_nonneg hnextR]
  have hc := shortcutLogCorrection_le_survival_loss hn
  have hsgn : 0 ≤ 1 - shortcutSurvival 1 n := by
    by_contra h
    have hneg := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 4 / 3) (lt_of_not_ge h)
    exact (not_lt_of_ge ((shortcutLogCorrection_nonneg n).trans hc)) hneg
  have hcost : shortcutLogCorrection n ≤ (1 - shortcutSurvival 1 n) *
      shortcutLogHeightPotential (shortcutStep n) := by
    calc
      _ ≤ (4 / 3 : ℝ) * (1 - shortcutSurvival 1 n) := hc
      _ = (1 - shortcutSurvival 1 n) * (4 / 3 : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpot hsgn
  have hlog := log_shortcutIterate_eq_parityDrift_add_correction hn 1
  simp only [iterate_one, shortcutParityDrift, shortcutSlope, Nat.cast_one, mul_one,
    sum_range_one, iterate_zero_apply] at hlog
  have hlog' : shortcutLogHeightPotential (shortcutStep n) - shortcutLogHeightPotential n =
      Real.log 3 * (if Even n then -(1 / 2 : ℝ) else 1 / 2) -
      (Real.log 2 - Real.log 3 / 2) + shortcutLogCorrection n := by
    unfold shortcutLogHeightPotential
    by_cases he : Even n
    · simp only [ite_eq_left he, Nat.cast_one, Real.log_one] at hlog ⊢
      linarith only [hlog]
    · simp only [ite_eq_right he, Nat.cast_ofNat] at hlog ⊢
      linarith only [hlog]
  calc
    _ = shortcutLogHeightPotential (shortcutStep n) - shortcutLogHeightPotential n -
        (1 - shortcutSurvival 1 n) * shortcutLogHeightPotential (shortcutStep n) := by ring
    _ ≤ _ := by linarith only [hlog', hcost]

/-- Weighted logarithmic height of the actual endpoints of all positive dyadic sources. -/
noncomputable def shortcutEndpointLogHeight (t : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (2^t), shortcutSurvival t n / (n : ℝ) *
    shortcutLogHeightPotential (shortcutStep^[t] n)

/-- Weighted logarithmic height introduced by the new sources at the next time. -/
noncomputable def shortcutEndpointLogHeightNewSources (t : ℕ) : ℝ :=
  ∑ n ∈ Ioc (2^t) (2^(t+1)), shortcutSurvival (t+1) n / (n : ℝ) *
    shortcutLogHeightPotential (shortcutStep^[t+1] n)

private theorem shortcutSurvival_succ_end_for_height (t n : ℕ) :
    shortcutSurvival (t + 1) n = shortcutSurvival t n * shortcutSurvival 1 (shortcutStep^[t] n) := by
  rw [shortcutSurvival, shortcutPrefixCorrection_add, neg_add, Real.exp_add]
  rfl

/-- The signed sum bounds the change of weighted log height after subtracting new sources. -/
theorem shortcutEndpointLogHeight_sub_le_oddContrast (t : ℕ) :
    shortcutEndpointLogHeight (t+1) - shortcutEndpointLogHeight t -
        shortcutEndpointLogHeightNewSources t ≤
      Real.log 3 * shortcutEndpointOddContrast t -
        (Real.log 2 - Real.log 3 / 2) * shortcutEndpointHarmonicSum t := by
  have hle : (2 : ℕ)^t ≤ 2^(t+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ t)
  have hunion : Icc 1 (2^(t+1)) = Icc 1 (2^t) ∪ Ioc (2^t) (2^(t+1)) := by
    ext n
    simp only [mem_Icc, mem_Ioc, mem_union]
    have hi : 0 < (2 : ℕ)^t := by positivity
    omega
  have hd : Disjoint (Icc 1 (2^t)) (Ioc (2^t) (2^(t+1))) := by
    refine Finset.disjoint_left.mpr ?_
    simp only [mem_Icc, mem_Ioc]
    omega
  unfold shortcutEndpointLogHeightNewSources shortcutEndpointOddContrast
    shortcutEndpointHarmonicSum harmonicSum shortcutEndpointLogHeight
  rw [hunion, sum_union hd, add_sub_right_comm, add_sub_cancel_right,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro n hn
  have hnPos := (mem_Icc.mp hn).1
  have hy : 0 < shortcutStep^[t] n := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
    rw [← hi]
    exact iterate_collatzStep_pos hnPos i
  have hw : 0 ≤ shortcutSurvival t n / (n : ℝ) := by unfold shortcutSurvival; positivity
  have h := mul_le_mul_of_nonneg_left (shortcutLogHeightPotential_step hy) hw
  rw [shortcutSurvival_succ_end_for_height, iterate_succ_apply']
  convert h using 1 <;> ring

/-- The one-sided log height bound telescopes on any finite interval of clocks. -/
theorem shortcutEndpointLogHeight_telescope (M : ℕ) :
    shortcutEndpointLogHeight M - shortcutEndpointLogHeight 0 -
        (∑ t ∈ range M, shortcutEndpointLogHeightNewSources t) ≤
      Real.log 3 * (∑ t ∈ range M, shortcutEndpointOddContrast t) -
        (Real.log 2 - Real.log 3 / 2) * (∑ t ∈ range M, shortcutEndpointHarmonicSum t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp only [Finset.sum_range_succ]
    have hstep := shortcutEndpointLogHeight_sub_le_oddContrast M
    linarith only [ih, hstep]

/-- The precritical harmonic and height floors, the new-source upper bound,
and a cofinal signed upper bound exclude divergence. The asymptotic inputs
are hypotheses on finite sums. -/
theorem noDivergentOrbit_of_cofinal_shortcutEndpointOddContrast
    (hhigh : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      (Real.log 3 / 4 - ε) * (M : ℝ)^2 ≤ ∑ t ∈ range M,
        (shortcutEndpointHarmonicSum t - harmonicSum (shortcutSurvival t) (2^(t/8))))
    (hheight : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      ((Real.log 3 / 2)^2 / 2 - ε) * (M : ℝ)^2 ≤ shortcutEndpointLogHeight M)
    (hnew : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      shortcutEndpointLogHeight 0 + (∑ t ∈ range M, shortcutEndpointLogHeightNewSources t) ≤
        (Real.log 2 * Real.log 3 / 4 + ε) * (M : ℝ)^2)
    (hsign : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ M ≥ N,
      (∑ t ∈ range M, shortcutEndpointOddContrast t) ≤ ε * (M : ℝ)^2) : NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
  obtain ⟨c, hc, hsmall⟩ := shortcutEndpointHarmonic_smallStarts_linear_of_unbounded hn hu
  let δ := Real.log 2 - Real.log 3 / 2
  have hδ : 0 < δ := by
    have hh : Real.log (3 : ℝ) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    dsimp [δ]
    linarith only [hh]
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  let ε := δ*c / (32 * (Real.log 3 + δ + 2))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεid : (Real.log 3 + δ + 2)*ε = δ*c/32 := by
    dsimp [ε]
    field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  have hall := (hhigh ε hε).and ((hheight ε hε).and (hnew ε hε))
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hall
  obtain ⟨M, hM, hupper⟩ := hsign ε hε (max (2*N + 4) N')
  obtain ⟨hhighM, hheightM, hnewM⟩ := hN' M ((le_max_right _ _).trans hM)
  have hMlarge : 2*N + 4 ≤ M := (le_max_left _ _).trans hM
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hfloor : (M : ℝ) / 4 ≤ (M / 2 : ℕ) := by
    have hcast : (M : ℝ) ≤ 4 * ((M / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show M ≤ 4 * (M / 2) by omega)
    linarith only [hcast]
  have hcount : (M : ℝ) / 2 ≤ ((Ico (M / 2) M).card : ℝ) := by
    rw [Nat.card_Ico]
    have hcast : (M : ℝ) ≤ 2 * ((M - M / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show M ≤ 2 * (M - M / 2) by omega)
    linarith only [hcast]
  have hsmallM : c / 8 * (M : ℝ)^2 ≤
      ∑ t ∈ range M, harmonicSum (shortcutSurvival t) (2^(t/8)) := by
    calc
      _ ≤ ((Ico (M / 2) M).card : ℝ) * (c * ((M : ℝ) / 4)) := by
        have hh := mul_le_mul_of_nonneg_right hcount (show 0 ≤ c * ((M : ℝ) / 4) by positivity)
        nlinarith only [hh]
      _ = ∑ _t ∈ Ico (M / 2) M, c * ((M : ℝ) / 4) := by simp
      _ ≤ ∑ t ∈ Ico (M / 2) M, harmonicSum (shortcutSurvival t) (2^(t/8)) := by
        apply Finset.sum_le_sum
        intro t ht
        have htLo := (mem_Ico.mp ht).1
        have hcast : ((M / 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast htLo
        exact (mul_le_mul_of_nonneg_left (hfloor.trans hcast) hc.le).trans (hN t (by omega))
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro t ht
          exact mem_range.mpr (mem_Ico.mp ht).2
        · intro t _ _
          unfold harmonicSum shortcutSurvival
          exact sum_nonneg (fun _ _ => by positivity)
  rw [sum_sub_distrib] at hhighM
  have hfull : (Real.log 3 / 4 - ε + c / 8) * (M : ℝ)^2 ≤
      ∑ t ∈ range M, shortcutEndpointHarmonicSum t := by
    nlinarith only [hhighM, hsmallM]
  have hfull' := mul_le_mul_of_nonneg_left hfull hδ.le
  have hupp' := mul_le_mul_of_nonneg_left hupper hlog3.le
  have htel := shortcutEndpointLogHeight_telescope M
  change _ ≤ _ - δ * _ at htel
  have hzero : δ*(Real.log 3 / 4) + (Real.log 3 / 2)^2 / 2 =
      Real.log 2 * Real.log 3 / 4 := by dsimp [δ]; ring
  have hbroadcast := congrArg (fun x : ℝ => x * (M : ℝ)^2) hzero
  have hscaledε := congrArg (fun x : ℝ => x * (M : ℝ)^2) hεid
  have hpos : 0 < (δ*c/32) * (M : ℝ)^2 := by positivity
  nlinarith only [hheightM, hnewM, hfull', hupp', htel, hbroadcast, hscaledε, hpos]

#print axioms shortcutEndpointLogHeight_sub_le_oddContrast
#print axioms shortcutEndpointLogHeight_telescope
#print axioms noDivergentOrbit_of_cofinal_shortcutEndpointOddContrast

end CollatzConjecture
