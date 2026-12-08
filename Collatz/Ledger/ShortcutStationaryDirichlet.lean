import Collatz.Ledger.ShortcutStationarySurvival
import Collatz.Ledger.ShortcutStationaryOnset
import Collatz.Ledger.PhysicalOddCountCriterion
import Mathlib.Analysis.PSeries

/-! # Dirichlet sums of a stationary survival profile -/

namespace CollatzConjecture

/-- The contribution of one source to a Dirichlet sum. -/
noncomputable def stationaryDirichletTerm (p : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  p n / (n : ℝ)^s

/-- The residue-two Dirichlet sum centered by one third of the full sum. -/
noncomputable def stationaryDirichletContrast (p : ℕ → ℝ) (s : ℝ) : ℝ :=
  (∑' k : ℕ, stationaryDirichletTerm p s (3*k+2)) -
    (1/3 : ℝ) * ∑' n : ℕ, stationaryDirichletTerm p s n

private theorem stationaryDirichletTerm_summable {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) :
    Summable (stationaryDirichletTerm p s) := by
  apply Summable.of_nonneg_of_le _ _ (Real.summable_one_div_nat_rpow.mpr hs)
  · intro n
    exact div_nonneg (hbound n).1 (by positivity)
  · intro n
    exact div_le_div_of_nonneg_right (hbound n).2 (by positivity)

private theorem shortcutStationaryProfile_double {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (n : ℕ) : p (2*n) = p n := by
  have he : Even (2*n) := Nat.even_iff.mpr (by omega)
  have hstep : shortcutStep (2*n) = n := by rw [shortcutStep, ite_eq_left he]; omega
  have hsurv : shortcutSurvival 1 (2*n) = 1 := by
    simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, he]
  rw [hp (2*n), hstep, hsurv, one_mul]

private theorem stationaryDirichletTerm_double_of_even_profile {p : ℕ → ℝ}
    (hdouble : ∀ n, p (2*n) = p n) (s : ℝ) (n : ℕ) :
    stationaryDirichletTerm p s (2*n) = (1/(2 : ℝ)^s) * stationaryDirichletTerm p s n := by
  rw [stationaryDirichletTerm, stationaryDirichletTerm, hdouble, Nat.cast_mul, Nat.cast_ofNat,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n)]
  ring

private theorem stationaryDirichletTerm_double {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (s : ℝ) (n : ℕ) :
    stationaryDirichletTerm p s (2*n) = (1/(2 : ℝ)^s) * stationaryDirichletTerm p s n :=
  stationaryDirichletTerm_double_of_even_profile (shortcutStationaryProfile_double hp) s n

private theorem stationaryDirichletTerm_residue_two_of_one_step (p : ℕ → ℝ) (s : ℝ) (k : ℕ) :
    stationaryDirichletTerm p s (3*k+2) =
      (2/3 : ℝ)^s * (stationaryDirichletTerm
        (fun n => shortcutSurvival 1 n * p (shortcutStep n)) s (2*k+1) *
          shortcutSurvival 1 (2*k+1)^(s-1)) := by
  let n := 2*k+1
  let y := 3*k+2
  let γ := shortcutSurvival 1 n
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  have hy : (0 : ℝ) < y := by dsimp [y]; positivity
  have hg : 0 < γ := Real.exp_pos _
  have ho : Odd n := Nat.odd_iff.mpr (by dsimp [n]; omega)
  have hstep : shortcutStep n = y := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    dsimp [n,y]
    omega
  have ht : (2 : ℝ)*(y : ℝ) = 3*(n : ℝ)+1 := by
    exact_mod_cast (show 2*y=3*n+1 by dsimp [y,n]; omega)
  have hscale : (3/2 : ℝ)*(n : ℝ) = γ*(y : ℝ) := by
    dsimp [γ]
    rw [shortcutSurvival_one_eq_odd_image_factor ho, hstep]
    field_simp
    linarith only [ht]
  have hpow : (3/2 : ℝ)^s * (n : ℝ)^s = γ^s * (y : ℝ)^s := by
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (3/2 : ℝ)) hn.le, hscale,
      Real.mul_rpow hg.le hy.le]
  have hcoeff : (2/3 : ℝ)^s = ((3/2 : ℝ)^s)⁻¹ := by
    rw [← Real.inv_rpow (by norm_num : 0 ≤ (3/2 : ℝ))]
    norm_num
  change stationaryDirichletTerm p s y =
    (2/3 : ℝ)^s * ((γ * p (shortcutStep n) / (n : ℝ)^s) * γ^(s-1))
  rw [stationaryDirichletTerm, hcoeff, hstep, Real.rpow_sub hg,
    Real.rpow_one]
  calc
    _ = p y * (γ^s / (γ^s * (y : ℝ)^s)) := by
      field_simp [(Real.rpow_pos_of_pos hg s).ne', (Real.rpow_pos_of_pos hy s).ne']
    _ = _ := by
      rw [← hpow]
      field_simp [hg.ne']

/-- The odd source reindex preserves a precise power of the first survival factor. -/
theorem stationaryDirichletTerm_residue_two {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (s : ℝ) (k : ℕ) :
    stationaryDirichletTerm p s (3*k+2) =
      (2/3 : ℝ)^s * (stationaryDirichletTerm p s (2*k+1) *
        shortcutSurvival 1 (2*k+1)^(s-1)) := by
  simpa only [stationaryDirichletTerm, ← hp] using
    stationaryDirichletTerm_residue_two_of_one_step p s k

private theorem tsum_nat_eq_divMod_blocks (f : ℕ → ℝ) (hf : Summable f) (d : ℕ) [NeZero d] :
    (∑' n : ℕ, f n) = ∑' k : ℕ, ∑ j : Fin d, f (k*d+j) := by
  let e := (Nat.divModEquiv d).symm
  calc
    _ = ∑' q : ℕ × Fin d, f (e q) := (e.tsum_eq f).symm
    _ = ∑' k : ℕ, ∑' j : Fin d, f (e (k,j)) := (hf.comp_injective e.injective).tsum_prod
    _ = _ := by simp [e, tsum_fintype]

private theorem tsum_nat_eq_even_odd (f : ℕ → ℝ) (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, (f (2*k) + f (2*k+1)) := by
  rw [tsum_nat_eq_divMod_blocks f hf 2]
  apply tsum_congr
  intro k
  simp [Fin.sum_univ_two, Nat.mul_comm]

private theorem summable_dirichlet_progression {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Summable (fun k : ℕ => stationaryDirichletTerm p s (d*k+r)) := by
  exact (stationaryDirichletTerm_summable hbound hs).comp_injective
    (fun _ _ h => mul_left_cancel₀ hd.ne' (Nat.add_right_cancel h))

private theorem stationaryDirichletSum_even_odd_of_even_profile {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hdouble : ∀ n, p (2*n) = p n) (hs : 1 < s) :
    (∑' n : ℕ, stationaryDirichletTerm p s n) =
      (∑' k : ℕ, stationaryDirichletTerm p s (2*k+1)) / (1 - 1/(2 : ℝ)^s) := by
  let f := stationaryDirichletTerm p s
  have hf : Summable f := stationaryDirichletTerm_summable hbound hs
  have hsum := tsum_nat_eq_even_odd f hf
  have hfₒ : Summable (fun k : ℕ => f (2*k+1)) := summable_dirichlet_progression hbound hs (by decide) 1
  simp_rw [show ∀ k : ℕ, f (2*k) = (1/(2 : ℝ)^s) * f k from
    stationaryDirichletTerm_double_of_even_profile hdouble s] at hsum
  rw [(hf.mul_left _).tsum_add hfₒ, tsum_mul_left] at hsum
  have hcoef : 0 < 1 - 1/(2 : ℝ)^s := by
    have hpow : (1 : ℝ) < (2 : ℝ)^s := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith only [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hpow]
  apply (eq_div_iff hcoef.ne').2
  linarith only [hsum]

private theorem stationaryDirichletSum_even_odd {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (hs : 1 < s) :
    (∑' n : ℕ, stationaryDirichletTerm p s n) =
      (∑' k : ℕ, stationaryDirichletTerm p s (2*k+1)) / (1 - 1/(2 : ℝ)^s) :=
  stationaryDirichletSum_even_odd_of_even_profile hbound (shortcutStationaryProfile_double hp) hs

private theorem shortcutSurvival_le_one_for_dirichlet (n : ℕ) : shortcutSurvival 1 n ≤ 1 := by
  have h : 0 ≤ shortcutPrefixCorrection 1 n :=
    Finset.sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
  rw [shortcutSurvival, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr h)

/-- The single-step stationarity defect of a profile restricted to a set of sources. -/
noncomputable def shortcutDirichletDefect (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  p n - shortcutSurvival 1 n * p (shortcutStep n)

/-- The coefficient of one odd source after its initial dyadic lifts are summed. -/
noncomputable def shortcutDirichletOddCoefficient (s : ℝ) (n : ℕ) : ℝ :=
  (2/3 : ℝ)^s * shortcutSurvival 1 n^(s-1) - 1/(3*(1-1/(2 : ℝ)^s))

private theorem weighted_odd_dirichlet_summable {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) :
    Summable (fun k : ℕ => stationaryDirichletTerm p s (2*k+1) *
      shortcutSurvival 1 (2*k+1)^(s-1)) := by
  apply Summable.of_nonneg_of_le _ _ (summable_dirichlet_progression hbound hs (by decide : 0 < 2) 1)
  · intro k
    exact mul_nonneg (div_nonneg (hbound _).1 (by positivity)) (by unfold shortcutSurvival; positivity)
  · intro k
    apply mul_le_of_le_one_right (div_nonneg (hbound _).1 (by positivity))
    exact Real.rpow_le_one (Real.exp_pos _).le (shortcutSurvival_le_one_for_dirichlet _)
      (by linarith)

/-- Even lifts can be exact while a stopped profile has a signed odd defect.
The Mellin contrast is the odd-source sum minus that weighted boundary term. -/
theorem stationaryDirichletContrast_eq_odd_terms_sub_defect {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hdouble : ∀ n, p (2*n) = p n) (hs : 1 < s) :
    stationaryDirichletContrast p s =
      (∑' k : ℕ, shortcutDirichletOddCoefficient s (2*k+1) *
        stationaryDirichletTerm p s (2*k+1)) -
      (2/3 : ℝ)^s * (∑' k : ℕ, stationaryDirichletTerm (shortcutDirichletDefect p) s (2*k+1) *
        shortcutSurvival 1 (2*k+1)^(s-1)) := by
  let step (n : ℕ) := shortcutSurvival 1 n * p (shortcutStep n)
  have hstep (n : ℕ) : 0 ≤ step n ∧ step n ≤ 1 := by
    have hγ : 0 ≤ shortcutSurvival 1 n := (Real.exp_pos _).le
    refine ⟨mul_nonneg hγ (hbound _).1, ?_⟩
    calc
      step n ≤ 1 * p (shortcutStep n) :=
        mul_le_mul_of_nonneg_right (shortcutSurvival_le_one_for_dirichlet n) (hbound _).1
      _ ≤ 1 := by simpa only [one_mul] using (hbound (shortcutStep n)).2
  let oddTerm (v : ℕ → ℝ) (k : ℕ) := stationaryDirichletTerm v s (2*k+1)
  let w (v : ℕ → ℝ) (k : ℕ) := oddTerm v k * shortcutSurvival 1 (2*k+1)^(s-1)
  have hp : Summable (w p) := weighted_odd_dirichlet_summable hbound hs
  have hq : Summable (w step) := weighted_odd_dirichlet_summable hstep hs
  have ho : Summable (oddTerm p) := summable_dirichlet_progression hbound hs (by decide) 1
  have hres : (∑' k : ℕ, stationaryDirichletTerm p s (3*k+2)) =
      (2/3 : ℝ)^s * ∑' k : ℕ, w step k := by
    rw [← tsum_mul_left]
    exact tsum_congr (stationaryDirichletTerm_residue_two_of_one_step p s)
  have hdefect : (∑' k : ℕ, w (shortcutDirichletDefect p) k) =
      (∑' k : ℕ, w p k) - ∑' k : ℕ, w step k := by
    rw [← hp.tsum_sub hq]
    apply tsum_congr
    intro k
    simp only [w, oddTerm, stationaryDirichletTerm, shortcutDirichletDefect, step, sub_div, sub_mul]
  have hmain : (∑' k : ℕ, shortcutDirichletOddCoefficient s (2*k+1) * oddTerm p k) =
      (2/3 : ℝ)^s * (∑' k : ℕ, w p k) -
      (1/(3*(1-1/(2 : ℝ)^s))) * ∑' k : ℕ, oddTerm p k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hp.mul_left _).tsum_sub (ho.mul_left _)]
    apply tsum_congr
    intro k
    simp only [shortcutDirichletOddCoefficient, w]
    ring
  rw [stationaryDirichletContrast, hres, stationaryDirichletSum_even_odd_of_even_profile hbound hdouble hs]
  change _ = (∑' k : ℕ, shortcutDirichletOddCoefficient s (2*k+1) * oddTerm p k) -
    (2/3 : ℝ)^s * ∑' k : ℕ, w (shortcutDirichletDefect p) k
  rw [hmain, hdefect]
  change (2/3 : ℝ)^s * (∑' k : ℕ, w step k) -
      (1/3 : ℝ) * ((∑' k : ℕ, oddTerm p k) / (1-1/(2 : ℝ)^s)) = _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem odd_dirichlet_coefficient_threeHalves_nonneg {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    0 ≤ shortcutDirichletOddCoefficient (3/2) n := by
  have hpow (x : ℝ) (hx : 0 < x) : x^(3/2 : ℝ) = x * Real.sqrt x := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hγ : (9/10 : ℝ) ≤ shortcutSurvival 1 n := by
    have hy : 5 ≤ shortcutStep n := by
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
      omega
    have hy' : (5 : ℝ) ≤ shortcutStep n := by exact_mod_cast hy
    rw [shortcutSurvival_one_eq_odd_image_factor ho]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10)
      (show (10 : ℝ) ≤ 2 * (shortcutStep n : ℝ) by linarith)
    linarith only [h]
  have hrootγ : (237/250 : ℝ) ≤ Real.sqrt (shortcutSurvival 1 n) :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) hγ)
  have hroot3 : (102/125 : ℝ) ≤ Real.sqrt (2/3 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hroot2 : (140/99 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hinv : 1/(2 * Real.sqrt (2 : ℝ)) ≤ (99/280 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 280/99)
      (show (280/99 : ℝ) ≤ 2 * Real.sqrt 2 by linarith only [hroot2])
    norm_num at h ⊢
    exact h
  have hden : (543/280 : ℝ) ≤ 3*(1-1/(2*Real.sqrt 2)) := by linarith only [hinv]
  have hc := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 543/280) hden
  have hmul := mul_le_mul hroot3 hrootγ (by norm_num : 0 ≤ (237/250 : ℝ)) (Real.sqrt_nonneg _)
  unfold shortcutDirichletOddCoefficient
  rw [show (3/2 : ℝ)-1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, hpow _ (by norm_num), hpow _ (by norm_num)]
  norm_num at hc hmul ⊢
  linarith only [hc, hmul]

/-- A profile with one odd defect has its exact proper-ancestor terms plus
one explicit dyadic root subtraction. -/
theorem stationaryDirichletContrast_eq_of_single_odd_defect {p : ℕ → ℝ} {s : ℝ} {a : ℕ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hdouble : ∀ n, p (2*n) = p n) (hs : 1 < s)
    (ha : Odd a) (hdefect : ∀ n, shortcutDirichletDefect p n = if n = a then p a else 0) :
    stationaryDirichletContrast p s =
      (∑' k : ℕ, if 2*k+1 = a then 0 else shortcutDirichletOddCoefficient s (2*k+1) *
        stationaryDirichletTerm p s (2*k+1)) -
      (1/(3*(1-1/(2 : ℝ)^s))) * stationaryDirichletTerm p s a := by
  let g (k : ℕ) := shortcutDirichletOddCoefficient s (2*k+1) * stationaryDirichletTerm p s (2*k+1)
  have hw := weighted_odd_dirichlet_summable hbound hs
  have ho := summable_dirichlet_progression hbound hs (by decide : 0 < 2) 1
  have hg : Summable g := by
    apply ((hw.mul_left ((2/3 : ℝ)^s)).sub (ho.mul_left (1/(3*(1-1/(2 : ℝ)^s))))).congr
    intro k
    dsimp [g, shortcutDirichletOddCoefficient]
    ring
  have hala := Nat.odd_iff.mp ha
  have hlabel : 2*(a/2)+1 = a := by omega
  have hindex (k : ℕ) : k = a/2 ↔ 2*k+1 = a := by omega
  have hskip : (∑' k : ℕ, g k) = g (a/2) + ∑' k : ℕ, if 2*k+1 = a then 0 else g k := by
    simpa only [hindex] using hg.tsum_eq_add_tsum_ite (a/2)
  have hdelta : (∑' k : ℕ, stationaryDirichletTerm (shortcutDirichletDefect p) s (2*k+1) *
      shortcutSurvival 1 (2*k+1)^(s-1)) = stationaryDirichletTerm p s a *
        shortcutSurvival 1 a ^ (s-1) := by
    rw [tsum_eq_single (a/2)]
    · simp [stationaryDirichletTerm, hlabel, hdefect]
    · intro k hk
      have hne : 2*k+1 ≠ a := fun h => hk ((hindex k).mpr h)
      simp [stationaryDirichletTerm, hdefect, hne]
  rw [stationaryDirichletContrast_eq_odd_terms_sub_defect hbound hdouble hs, hdelta]
  change (∑' k : ℕ, g k) - (2/3 : ℝ)^s * (stationaryDirichletTerm p s a *
      shortcutSurvival 1 a^(s-1)) = _
  rw [hskip]
  simp only [g, hlabel, shortcutDirichletOddCoefficient]
  ring

/-- A first-hit profile with one odd boundary has at most the root weight
times the dyadic factor available for negative signed charge. -/
theorem stationaryDirichletContrast_ge_neg_single_odd_defect {p : ℕ → ℝ} {a : ℕ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hdouble : ∀ n, p (2*n) = p n)
    (hsmall : p 1 = 0) (ha : Odd a)
    (hdefect : ∀ n, shortcutDirichletDefect p n = if n = a then p a else 0) :
    -(1/(3*(1-1/(2 : ℝ)^(3/2 : ℝ)))) * stationaryDirichletTerm p (3/2) a ≤
      stationaryDirichletContrast p (3/2) := by
  let s : ℝ := 3/2
  have hs : 1 < s := by norm_num [s]
  let g (k : ℕ) := shortcutDirichletOddCoefficient s (2*k+1) * stationaryDirichletTerm p s (2*k+1)
  have hw := weighted_odd_dirichlet_summable hbound hs
  have ho := summable_dirichlet_progression hbound hs (by decide : 0 < 2) 1
  have hg : Summable g := by
    apply ((hw.mul_left ((2/3 : ℝ)^s)).sub (ho.mul_left (1/(3*(1-1/(2 : ℝ)^s))))).congr
    intro k
    dsimp [g, shortcutDirichletOddCoefficient]
    ring
  have hpos (k : ℕ) : 0 ≤ g k := by
    by_cases hk : k = 0
    · simp [g, hk, stationaryDirichletTerm, hsmall]
    exact mul_nonneg (odd_dirichlet_coefficient_threeHalves_nonneg (by omega)
      (Nat.odd_iff.mpr (by omega))) (div_nonneg (hbound _).1 (by positivity))
  have hlabel : 2*(a/2)+1 = a := by have ha' := Nat.odd_iff.mp ha; omega
  have hbulk : shortcutDirichletOddCoefficient s a * stationaryDirichletTerm p s a ≤ ∑' k, g k := by
    have h := hg.sum_le_tsum ({a/2} : Finset ℕ) (fun k _ => hpos k)
    simpa only [Finset.sum_singleton, g, hlabel] using h
  have hdelta : (∑' k : ℕ, stationaryDirichletTerm (shortcutDirichletDefect p) s (2*k+1) *
      shortcutSurvival 1 (2*k+1)^(s-1)) = stationaryDirichletTerm p s a *
        shortcutSurvival 1 a ^ (s-1) := by
    rw [tsum_eq_single (a/2)]
    · simp [stationaryDirichletTerm, hlabel, hdefect]
    · intro k hk
      have hne : 2*k+1 ≠ a := by omega
      simp [stationaryDirichletTerm, hdefect, hne]
  change -(1/(3*(1-1/(2 : ℝ)^s))) * stationaryDirichletTerm p s a ≤ stationaryDirichletContrast p s
  rw [stationaryDirichletContrast_eq_odd_terms_sub_defect hbound hdouble hs, hdelta]
  calc
    _ = shortcutDirichletOddCoefficient s a * stationaryDirichletTerm p s a -
        (2/3 : ℝ)^s * (stationaryDirichletTerm p s a * shortcutSurvival 1 a^(s-1)) := by
      unfold shortcutDirichletOddCoefficient
      ring
    _ ≤ _ := sub_le_sub_right hbulk _

/-- Restrict the stationary weight to the genuine ancestors of `a`. -/
noncomputable def shortcutDirichletAncestorProfile (p : ℕ → ℝ) (a n : ℕ) : ℝ := by
  classical
  exact if ∃ t : ℕ, shortcutStep^[t] n = a then p n else 0

private theorem shortcut_hits_iff_step_of_ne {n a : ℕ} (hne : n ≠ a) :
    (∃ t : ℕ, shortcutStep^[t] n = a) ↔ ∃ t : ℕ, shortcutStep^[t] (shortcutStep n) = a := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero => exact (hne ht).elim
    | succ t => exact ⟨t, by simpa only [Function.iterate_succ_apply] using ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t + 1, by simpa only [Function.iterate_succ_apply] using ht⟩

/-- Restricting to all ancestors of a nonperiodic target creates exactly one
boundary defect, at that target. -/
theorem shortcutDirichletAncestorProfile_defect {p : ℕ → ℝ} {a : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (ha : ∀ t : ℕ, 0 < t → shortcutStep^[t] a ≠ a) (n : ℕ) :
    shortcutDirichletDefect (shortcutDirichletAncestorProfile p a) n = if n = a then p a else 0 := by
  classical
  by_cases h : n = a
  · subst n
    have hself : ∃ t : ℕ, shortcutStep^[t] a = a := ⟨0, rfl⟩
    have hno : ¬∃ t : ℕ, shortcutStep^[t] (shortcutStep a) = a := by
      rintro ⟨t, ht⟩
      apply ha (t + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using ht
    simp [shortcutDirichletDefect, shortcutDirichletAncestorProfile, hself, hno]
  · have hh := shortcut_hits_iff_step_of_ne h
    by_cases hh' : ∃ t : ℕ, shortcutStep^[t] (shortcutStep n) = a
    · have hself := hh.mpr hh'
      simp [shortcutDirichletDefect, shortcutDirichletAncestorProfile, h, hself, hh', hp n]
    · have hself : ¬∃ t : ℕ, shortcutStep^[t] n = a := fun hh₀ => hh' (hh.mp hh₀)
      simp [shortcutDirichletDefect, shortcutDirichletAncestorProfile, h, hself, hh']

/-- A complete predecessor set of an odd nonperiodic target can contribute
negative charge only up to its root weight times the dyadic factor. -/
theorem stationaryDirichletContrast_ge_neg_odd_ancestor_cut {p : ℕ → ℝ} {a : ℕ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (ha : Odd a) (hnp : ∀ t : ℕ, 0 < t → shortcutStep^[t] a ≠ a)
    (h₁ : ¬∃ t : ℕ, shortcutStep^[t] 1 = a) :
    -(1/(3*(1-1/(2 : ℝ)^(3/2 : ℝ)))) * stationaryDirichletTerm p (3/2) a ≤
      stationaryDirichletContrast (shortcutDirichletAncestorProfile p a) (3/2) := by
  classical
  let v := shortcutDirichletAncestorProfile p a
  have hv : v a = p a := by
    have hself : ∃ t : ℕ, shortcutStep^[t] a = a := ⟨0, rfl⟩
    simp [v, shortcutDirichletAncestorProfile, hself]
  have hbound' (n : ℕ) : 0 ≤ v n ∧ v n ≤ 1 := by
    unfold v shortcutDirichletAncestorProfile
    split_ifs <;> simp [hbound n]
  have hdouble (n : ℕ) : v (2*n) = v n := by
    have hneq : 2*n ≠ a := fun h => (Nat.not_even_iff_odd.mpr ha) (h ▸ even_two_mul n)
    have hstep : shortcutStep (2*n) = n := by
      rw [shortcutStep, ite_eq_left (even_two_mul n)]
      omega
    have hh := shortcut_hits_iff_step_of_ne hneq
    rw [hstep] at hh
    unfold v shortcutDirichletAncestorProfile
    simp only [hh, shortcutStationaryProfile_double hp]
  have hsmall : v 1 = 0 := by simp [v, shortcutDirichletAncestorProfile, h₁]
  have hdefect (n : ℕ) : shortcutDirichletDefect v n = if n = a then v a else 0 := by
    rw [hv]
    exact shortcutDirichletAncestorProfile_defect hp hnp n
  have h := stationaryDirichletContrast_ge_neg_single_odd_defect hbound' hdouble hsmall ha hdefect
  simpa only [stationaryDirichletTerm, hv] using h

private theorem stationaryDirichletCorrection_summable {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) :
    Summable (fun k : ℕ => stationaryDirichletTerm p s (2*k+1) *
      (1-shortcutSurvival 1 (2*k+1)^(s-1))) := by
  have hf : Summable (fun k : ℕ => stationaryDirichletTerm p s (2*k+1)) :=
    (stationaryDirichletTerm_summable hbound hs).comp_injective (by
      intro k l h
      change 2*k+1=2*l+1 at h
      omega)
  apply Summable.of_nonneg_of_le _ _ hf
  · intro k
    have hγ : 0 ≤ shortcutSurvival 1 (2*k+1) := (Real.exp_pos _).le
    have hpow := Real.rpow_le_one hγ (shortcutSurvival_le_one_for_dirichlet _) (by linarith : 0 ≤ s-1)
    exact mul_nonneg (div_nonneg (hbound _).1 (by positivity)) (sub_nonneg.mpr hpow)
  · intro k
    have hγ : 0 ≤ shortcutSurvival 1 (2*k+1) := (Real.exp_pos _).le
    have hpow : 0 ≤ shortcutSurvival 1 (2*k+1)^(s-1) := Real.rpow_nonneg hγ _
    have hfpos : 0 ≤ stationaryDirichletTerm p s (2*k+1) :=
      div_nonneg (hbound _).1 (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 hpow) hfpos

/-- In the absolutely convergent range the full centered Dirichlet sum is
an explicit coefficient times the odd-source sum minus the odd correction. -/
theorem stationaryDirichletContrast_eq {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (hs : 1 < s) :
    stationaryDirichletContrast p s =
      ((2/3 : ℝ)^s - 1/(3*(1-1/(2 : ℝ)^s))) *
        (∑' k : ℕ, stationaryDirichletTerm p s (2*k+1)) -
      (2/3 : ℝ)^s * (∑' k : ℕ, stationaryDirichletTerm p s (2*k+1) *
        (1-shortcutSurvival 1 (2*k+1)^(s-1))) := by
  let o := fun k : ℕ => stationaryDirichletTerm p s (2*k+1)
  let loss := fun k : ℕ => o k * (1-shortcutSurvival 1 (2*k+1)^(s-1))
  have hOdd : Summable o := (stationaryDirichletTerm_summable hbound hs).comp_injective (by
    intro k l h
    change 2*k+1=2*l+1 at h
    omega)
  have hcorr : Summable loss := stationaryDirichletCorrection_summable hbound hs
  have hres : (∑' k : ℕ, stationaryDirichletTerm p s (3*k+2)) =
      (2/3 : ℝ)^s * (∑' k : ℕ, o k * shortcutSurvival 1 (2*k+1)^(s-1)) := by
    rw [← tsum_mul_left]
    exact tsum_congr (stationaryDirichletTerm_residue_two hp s)
  have hsplit : (∑' k : ℕ, o k * shortcutSurvival 1 (2*k+1)^(s-1)) =
      (∑' k : ℕ, o k) - (∑' k : ℕ, loss k) := by
    rw [← hOdd.tsum_sub hcorr]
    apply tsum_congr
    intro k
    dsimp [loss]
    ring
  rw [stationaryDirichletContrast, hres, hsplit, stationaryDirichletSum_even_odd hbound hp hs]
  simp only [div_eq_mul_inv, mul_inv_rev]
  dsimp [o, loss]
  ring

/-- At exponent two the centered Dirichlet sum is strictly negative as
soon as a stationary profile has positive weight at any odd source. -/
theorem stationaryDirichletContrast_two_neg {p : ℕ → ℝ} {a : ℕ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (ha : Odd a) (hap : 0 < p a) : stationaryDirichletContrast p 2 < 0 := by
  let loss := fun k : ℕ => stationaryDirichletTerm p 2 (2*k+1) *
    (1-shortcutSurvival 1 (2*k+1)^(2-1 : ℝ))
  have hs : (1 : ℝ) < 2 := by norm_num
  have hsum : Summable loss := stationaryDirichletCorrection_summable hbound hs
  have hnonneg (k : ℕ) : 0 ≤ loss k := by
    dsimp [loss]
    norm_num only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one]
    exact mul_nonneg (div_nonneg (hbound _).1 (by positivity))
      (sub_nonneg.mpr (shortcutSurvival_le_one_for_dirichlet _))
  have hk : 2*(a/2)+1=a := by
    have h := Nat.odd_iff.mp ha
    omega
  have hslot : 0 < loss (a/2) := by
    dsimp [loss]
    rw [hk, show (2:ℝ)-1=1 by norm_num, Real.rpow_one, shortcutSurvival_one_eq_odd_image_factor ha,
      sub_sub_cancel]
    have hy : 0 < shortcutStep a := by
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ha)]
      have h := Nat.odd_iff.mp ha
      omega
    have haR : (0 : ℝ) < a := by exact_mod_cast ha.pos
    have hyR : (0 : ℝ) < shortcutStep a := by exact_mod_cast hy
    exact mul_pos (div_pos hap (Real.rpow_pos_of_pos haR _)) (by positivity)
  have ht : 0 < ∑' k : ℕ, loss k := by
    apply hslot.trans_le
    have hh := hsum.sum_le_tsum ({a/2} : Finset ℕ) (fun k _ => hnonneg k)
    simpa using hh
  rw [stationaryDirichletContrast_eq hbound hp hs]
  norm_num only [Real.rpow_two]
  norm_num
  dsimp [loss] at ht
  norm_num at ht
  linarith only [ht]

private theorem dirichlet_threeHalves_coefficient_pos :
    0 < (2/3 : ℝ)^(3/2 : ℝ) * (21/22) - 1/(3*(1-1/(2 : ℝ)^(3/2 : ℝ))) := by
  have hpow (x : ℝ) (hx : 0 < x) : x^(3/2 : ℝ) = x * Real.sqrt x := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hroot₁ : (40/49 : ℝ) ≤ Real.sqrt (2/3) := Real.le_sqrt_of_sq_le (by norm_num)
  have hroot₂ : (7/5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [hpow _ (by norm_num), hpow _ (by norm_num)]
  have hinv : 1/(2*Real.sqrt (2 : ℝ)) ≤ (5/14 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 14/5)
      (show (14/5 : ℝ) ≤ 2*Real.sqrt 2 by linarith)
    norm_num at h ⊢
    exact h
  have hden : (27/14 : ℝ) ≤ 3*(1-1/(2*Real.sqrt 2)) := by linarith only [hinv]
  have hsm := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 27/14) hden
  rw [show (1 : ℝ)/(27/14) = 14/27 by norm_num] at hsm
  linarith only [hroot₁, hsm]

/-- A profile whose first occupied positive label is at least seven has
positive centered Dirichlet contrast at exponent three halves. -/
theorem stationaryDirichletContrast_threeHalves_pos {p : ℕ → ℝ} {a : ℕ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hsmall : ∀ n, 0 < n → n < 7 → p n = 0)
    (ha : Odd a) (hap : 0 < p a) : stationaryDirichletContrast p (3/2) > 0 := by
  let s : ℝ := 3/2
  have hs : 1 < s := by norm_num [s]
  let o := fun k : ℕ => stationaryDirichletTerm p s (2*k+1)
  let loss := fun k : ℕ => o k * (1-shortcutSurvival 1 (2*k+1)^(s-1))
  have hOdd : Summable o := (stationaryDirichletTerm_summable hbound hs).comp_injective (by
    intro k l h
    change 2*k+1=2*l+1 at h
    omega)
  have hcorr : Summable loss := stationaryDirichletCorrection_summable hbound hs
  have hnonneg (k : ℕ) : 0 ≤ o k := div_nonneg (hbound _).1 (by positivity)
  have hk : 2*(a/2)+1=a := by
    have h := Nat.odd_iff.mp ha
    omega
  have hslot : 0 < o (a/2) := by
    dsimp [o, stationaryDirichletTerm]
    rw [hk]
    exact div_pos hap (Real.rpow_pos_of_pos (by exact_mod_cast ha.pos) _)
  have htotal : 0 < ∑' k : ℕ, o k := by
    apply hslot.trans_le
    simpa using hOdd.sum_le_tsum ({a/2} : Finset ℕ) (fun k _ => hnonneg k)
  have hpoint (k : ℕ) : loss k ≤ (1/22 : ℝ) * o k := by
    let n := 2*k+1
    let γ := shortcutSurvival 1 n
    have hn : 0 < n := by dsimp [n]; omega
    by_cases ht : n < 7
    · have hz : p n = 0 := hsmall n hn ht
      simp [loss, o, stationaryDirichletTerm, ← show n = 2*k+1 from rfl, hz]
    have ho : Odd n := Nat.odd_iff.mpr (by dsimp [n]; omega)
    have hγ : 0 ≤ γ := (Real.exp_pos _).le
    have hγone : γ ≤ 1 := shortcutSurvival_le_one_for_dirichlet n
    have hT : 11 ≤ shortcutStep n := by
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
      omega
    have hTR : (11 : ℝ) ≤ shortcutStep n := by exact_mod_cast hT
    have hγlb : (21/22 : ℝ) ≤ γ := by
      dsimp [γ]
      rw [shortcutSurvival_one_eq_odd_image_factor ho]
      have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 22)
        (show (22 : ℝ) ≤ 2*(shortcutStep n : ℝ) by linarith)
      linarith only [hh]
    have hsq : γ^2 ≤ γ := by simpa [pow_two] using mul_le_of_le_one_right hγ hγone
    have hpow : γ^(s-1) ≥ (21/22 : ℝ) := by
      rw [show s-1=1/2 by norm_num [s], ← Real.sqrt_eq_rpow]
      exact hγlb.trans (Real.le_sqrt_of_sq_le hsq)
    have h := mul_le_mul_of_nonneg_left (show 1-γ^(s-1) ≤ 1/22 by linarith only [hpow]) (hnonneg k)
    simpa only [loss, γ, n, mul_comm] using h
  have hc := hcorr.tsum_le_tsum hpoint (hOdd.mul_left (1/22 : ℝ))
  rw [tsum_mul_left] at hc
  have hscale : 0 ≤ (2/3 : ℝ)^s := by positivity
  have hc' := mul_le_mul_of_nonneg_left hc hscale
  change 0 < stationaryDirichletContrast p s
  rw [stationaryDirichletContrast_eq hbound hp hs]
  have hpos := mul_pos dirichlet_threeHalves_coefficient_pos htotal
  change 0 < ((2/3 : ℝ)^s * (21/22) - 1/(3*(1-1/(2 : ℝ)^s))) * (∑' k : ℕ, o k) at hpos
  change 0 < ((2/3 : ℝ)^s - 1/(3*(1-1/(2 : ℝ)^s))) * (∑' k : ℕ, o k) -
    (2/3 : ℝ)^s * (∑' k : ℕ, loss k)
  calc
    0 < _ := hpos
    _ = ((2/3 : ℝ)^s - 1/(3*(1-1/(2 : ℝ)^s))) * (∑' k : ℕ, o k) -
      (2/3 : ℝ)^s * ((1/22 : ℝ)*(∑' k : ℕ, o k)) := by ring
    _ ≤ _ := sub_le_sub_left hc' _

/-- It suffices to prove a one-sided Dirichlet contrast bound at a single
convergent exponent on stationary survival profiles. -/
theorem noDivergentOrbit_iff_stationaryDirichletContrast_threeHalves_nonpos :
    NoDivergentOrbit ↔ ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) →
      stationaryDirichletContrast p (3/2) ≤ 0 := by
  rw [noDivergentOrbit_iff_stationaryProfiles_vanish]
  constructor
  · intro h p hbound hp
    have hterm (n : ℕ) : stationaryDirichletTerm p (3/2) n = 0 := by
      cases n with
      | zero => norm_num [stationaryDirichletTerm, Real.zero_rpow]
      | succ n => simp [stationaryDirichletTerm, h p hbound hp _ (Nat.succ_pos n)]
    simp [stationaryDirichletContrast, hterm]
  · classical
    intro h p hbound hp n hn
    by_contra hne
    have hne' : ∃ m : ℕ, 0 < m ∧ 0 < p m :=
      ⟨n, hn, lt_of_le_of_ne (hbound n).1 (Ne.symm hne)⟩
    let a := Nat.find hne'
    have ha : 0 < a := (Nat.find_spec hne').1
    have hpa : 0 < p a := (Nat.find_spec hne').2
    have hmin (m : ℕ) (hm : 0 < m) (hpm : 0 < p m) : a ≤ m := Nat.find_min' hne' ⟨hm, hpm⟩
    have hmod := (shortcutStationary_minimum_residues hp ha hpa hmin).2.1
    have hao : Odd a := Nat.odd_iff.mpr (by omega)
    have hsmall (m : ℕ) (hm : 0 < m) (hm7 : m < 7) : p m = 0 := by
      obtain ⟨i, hi⟩ := reachesOne_of_pos_le_one_hundred hm (by omega)
      apply shortcutStationaryProfile_eq_zero_of_bounded hbound hp hm
      by_contra hbad
      have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit m).2 hbad
      have hOne : HasUnboundedOrbit 1 := hi ▸ hasUnboundedOrbit_iterate hu i
      exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit 1).1 hOne)
        ⟨4, fun j => by rcases iterate_one_mem j with h | h | h <;> omega⟩
    exact (not_lt_of_ge (h p hbound hp)) (stationaryDirichletContrast_threeHalves_pos hbound hp hsmall hao hpa)

/-- The Dirichlet mass on a residue modulo six. Representatives one, three
and five select odd starts of residues one, zero and two modulo three. -/
noncomputable def stationaryDirichletOddClass (p : ℕ → ℝ) (s : ℝ) (r : ℕ) : ℝ :=
  ∑' k : ℕ, stationaryDirichletTerm p s (6*k+r)

private theorem stationaryDirichlet_residues_one_two_of_even_profile {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hdouble : ∀ n, p (2*n) = p n) (hs : 1 < s) :
    (∑' k : ℕ, stationaryDirichletTerm p s (3*k+1)) = stationaryDirichletOddClass p s 1 +
        (1/(2 : ℝ)^s) * (∑' k : ℕ, stationaryDirichletTerm p s (3*k+2)) ∧
    (∑' k : ℕ, stationaryDirichletTerm p s (3*k+2)) = stationaryDirichletOddClass p s 5 +
        (1/(2 : ℝ)^s) * (∑' k : ℕ, stationaryDirichletTerm p s (3*k+1)) := by
  let f := stationaryDirichletTerm p s
  let q := 1/(2 : ℝ)^s
  have h1 : Summable (fun k : ℕ => f (3*k+1)) := summable_dirichlet_progression hbound hs (by decide) 1
  have h2 : Summable (fun k : ℕ => f (3*k+2)) := summable_dirichlet_progression hbound hs (by decide) 2
  have hA1 : Summable (fun k : ℕ => f (6*k+1)) := summable_dirichlet_progression hbound hs (by decide) 1
  have hA2 : Summable (fun k : ℕ => f (6*k+5)) := summable_dirichlet_progression hbound hs (by decide) 5
  constructor
  · change (∑' k : ℕ, f (3*k+1)) = (∑' k : ℕ, f (6*k+1)) + q*(∑' k : ℕ, f (3*k+2))
    calc
      _ = ∑' k : ℕ, (f (3*(2*k)+1)+f (3*(2*k+1)+1)) :=
        tsum_nat_eq_even_odd (fun k : ℕ => f (3*k+1)) h1
      _ = ∑' k : ℕ, (f (6*k+1)+q * f (3*k+2)) := by
        apply tsum_congr
        intro k
        rw [show 3*(2*k)+1=6*k+1 by omega, show 3*(2*k+1)+1=2*(3*k+2) by omega]
        rw [show f (2*(3*k+2)) = q*f (3*k+2) from stationaryDirichletTerm_double_of_even_profile hdouble s _]
      _ = _ := by rw [hA1.tsum_add (h2.mul_left q), tsum_mul_left]
  · change (∑' k : ℕ, f (3*k+2)) = (∑' k : ℕ, f (6*k+5)) + q*(∑' k : ℕ, f (3*k+1))
    calc
      _ = ∑' k : ℕ, (f (3*(2*k)+2)+f (3*(2*k+1)+2)) :=
        tsum_nat_eq_even_odd (fun k : ℕ => f (3*k+2)) h2
      _ = ∑' k : ℕ, (f (6*k+5)+q * f (3*k+1)) := by
        apply tsum_congr
        intro k
        rw [show 3*(2*k)+2=2*(3*k+1) by omega, show 3*(2*k+1)+2=6*k+5 by omega]
        rw [show f (2*(3*k+1)) = q*f (3*k+1) from stationaryDirichletTerm_double_of_even_profile hdouble s _]
        exact add_comm _ _
      _ = _ := by rw [hA2.tsum_add (h1.mul_left q), tsum_mul_left]

private theorem stationaryDirichletOddSum_eq_classes {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) :
    (∑' k : ℕ, stationaryDirichletTerm p s (2*k+1)) = stationaryDirichletOddClass p s 3 +
      stationaryDirichletOddClass p s 1 + stationaryDirichletOddClass p s 5 := by
  let f := stationaryDirichletTerm p s
  have hOdd : Summable (fun k : ℕ => f (2*k+1)) := summable_dirichlet_progression hbound hs (by decide) 1
  have hA0 : Summable (fun k : ℕ => f (6*k+3)) := summable_dirichlet_progression hbound hs (by decide) 3
  have hA1 : Summable (fun k : ℕ => f (6*k+1)) := summable_dirichlet_progression hbound hs (by decide) 1
  have hA2 : Summable (fun k : ℕ => f (6*k+5)) := summable_dirichlet_progression hbound hs (by decide) 5
  calc
    _ = ∑' k : ℕ, ∑ j : Fin 3, f (2*(k*3+j)+1) := tsum_nat_eq_divMod_blocks _ hOdd 3
    _ = ∑' k : ℕ, (f (6*k+3)+f (6*k+1)+f (6*k+5)) := by
      apply tsum_congr
      intro k
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [show 2*(k*3+0)+1=6*k+1 by omega, show 2*(k*3+1)+1=6*k+3 by omega,
        show 2*(k*3+2)+1=6*k+5 by omega]
      rw [add_comm (f (6*k+1))]
    _ = _ := by rw [(hA0.add hA1).tsum_add hA2, hA0.tsum_add hA1]; rfl

/-- Any bounded three-residue weight on the odd sources is absolutely summable. -/
theorem stationaryDirichletOdd_weight_abs_summable {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) (c : ℕ → ℝ) :
    Summable (fun n : {n : ℕ // Odd n} => |c (n.val % 3) * stationaryDirichletTerm p s n.val|) := by
  let M := |c 0| + |c 1| + |c 2|
  have h := (stationaryDirichletTerm_summable hbound hs).comp_injective
    (Subtype.val_injective : Function.Injective (fun n : {n : ℕ // Odd n} => n.val))
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (h.mul_left M)
  intro n
  have hv : 0 ≤ stationaryDirichletTerm p s n.val := div_nonneg (hbound _).1 (by positivity)
  have hM : |c (n.val % 3)| ≤ M := by
    have hr : n.val % 3 = 0 ∨ n.val % 3 = 1 ∨ n.val % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> rw [hr] <;> dsimp [M] <;>
      linarith only [abs_nonneg (c 0), abs_nonneg (c 1), abs_nonneg (c 2)]
  rw [abs_mul, abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_right hM hv

private def stationaryDirichletOddIndexEquiv : ℕ ≃ {n : ℕ // Odd n} where
  toFun k := ⟨2*k+1, Nat.odd_iff.mpr (by omega)⟩
  invFun n := n.val / 2
  left_inv k := by dsimp; omega
  right_inv n := by
    apply Subtype.ext
    have h := Nat.odd_iff.mp n.property
    dsimp
    omega

set_option maxHeartbeats 1200000 in
private theorem stationaryDirichletOdd_weight_eq_classes {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) (c : ℕ → ℝ) :
    (∑' n : {n : ℕ // Odd n}, c (n.val % 3) * stationaryDirichletTerm p s n.val) =
      c 0 * stationaryDirichletOddClass p s 3 + c 1 * stationaryDirichletOddClass p s 1 +
        c 2 * stationaryDirichletOddClass p s 5 := by
  let f := stationaryDirichletTerm p s
  let g (k : ℕ) := c ((2*k+1) % 3) * f (2*k+1)
  have ha := stationaryDirichletOdd_weight_abs_summable hbound hs c
  have hg : Summable g := by
    have hn : Summable (fun n : {n : ℕ // Odd n} =>
        c (n.val % 3) * stationaryDirichletTerm p s n.val) :=
      ha.of_norm_bounded (fun n => by rw [Real.norm_eq_abs])
    have h := hn.comp_injective stationaryDirichletOddIndexEquiv.injective
    change Summable g at h
    exact h
  have hA0 : Summable (fun k : ℕ => f (6*k+3)) := summable_dirichlet_progression hbound hs (by decide) 3
  have hA1 : Summable (fun k : ℕ => f (6*k+1)) := summable_dirichlet_progression hbound hs (by decide) 1
  have hA2 : Summable (fun k : ℕ => f (6*k+5)) := summable_dirichlet_progression hbound hs (by decide) 5
  calc
    _ = ∑' k : ℕ, g k := (stationaryDirichletOddIndexEquiv.tsum_eq _).symm
    _ = ∑' k : ℕ, ∑ j : Fin 3, g (k*3+j) := tsum_nat_eq_divMod_blocks g hg 3
    _ = ∑' k : ℕ, (c 0*f (6*k+3)+c 1*f (6*k+1)+c 2*f (6*k+5)) := by
      apply tsum_congr
      intro k
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, g]
      rw [show 2*(k*3+0)+1=6*k+1 by omega, show 2*(k*3+1)+1=6*k+3 by omega,
        show 2*(k*3+2)+1=6*k+5 by omega,
        show (6*k+1)%3=1 by omega, show (6*k+3)%3=0 by omega, show (6*k+5)%3=2 by omega]
      rw [add_comm (c 1 * f (6*k+1))]
    _ = _ := by
      rw [((hA0.mul_left (c 0)).add (hA1.mul_left (c 1))).tsum_add (hA2.mul_left (c 2)),
        (hA0.mul_left (c 0)).tsum_add (hA1.mul_left (c 1))]
      simp only [tsum_mul_left, stationaryDirichletOddClass, f]

/-- Summing all initial dyadic lifts gives an exact weighted sum over the
odd sources, with one coefficient per ternary residue. -/
theorem stationaryDirichletContrast_mul_eq_odd_weighted_of_even_profile {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hdouble : ∀ n, p (2*n) = p n) (hs : 1 < s)
    (c : ℕ → ℝ) (hc₀ : c 0 = -(1 + 1/(2 : ℝ)^s))
    (hc₁ : c 1 = 2 * (1/(2 : ℝ)^s) - 1) (hc₂ : c 2 = 2 - 1/(2 : ℝ)^s) :
    3 * (1 - (1/(2 : ℝ)^s)^2) * stationaryDirichletContrast p s =
      ∑' n : {n : ℕ // Odd n}, c (n.val % 3) * stationaryDirichletTerm p s n.val := by
  let q := 1/(2 : ℝ)^s
  let A₀ := stationaryDirichletOddClass p s 3
  let A₁ := stationaryDirichletOddClass p s 1
  let A₂ := stationaryDirichletOddClass p s 5
  let F (r : ℕ) := ∑' k : ℕ, stationaryDirichletTerm p s (3*k+r)
  let G := ∑' k : ℕ, stationaryDirichletTerm p s k
  obtain ⟨h₁, h₂⟩ := stationaryDirichlet_residues_one_two_of_even_profile hbound hdouble hs
  change F 1 = A₁ + q * F 2 at h₁
  change F 2 = A₂ + q * F 1 at h₂
  have hres : (1-q^2)*F 2 = A₂ + q*A₁ := by linear_combination h₂ + q*h₁
  have hAll := stationaryDirichletSum_even_odd_of_even_profile hbound hdouble hs
  rw [stationaryDirichletOddSum_eq_classes hbound hs] at hAll
  change G = (A₀ + A₁ + A₂)/(1-q) at hAll
  have hq : q < 1 := by
    dsimp [q]
    exact (div_lt_one (by positivity)).2 (Real.one_lt_rpow (by norm_num) (by linarith))
  have hf : G * (1-q) = A₀ + A₁ + A₂ := (eq_div_iff (by linarith : 1-q ≠ 0)).mp hAll
  rw [stationaryDirichletOdd_weight_eq_classes hbound hs c, hc₀, hc₁, hc₂]
  change 3*(1-q^2)*(F 2 - (1/3 : ℝ)*G) = -(1+q)*A₀ + (2*q-1)*A₁ + (2-q)*A₂
  linear_combination 3*hres - (1+q)*hf

/-- The weighted odd-source reindex for a stationary profile. -/
theorem stationaryDirichletContrast_mul_eq_odd_weighted {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (hs : 1 < s)
    (c : ℕ → ℝ) (hc₀ : c 0 = -(1 + 1/(2 : ℝ)^s))
    (hc₁ : c 1 = 2 * (1/(2 : ℝ)^s) - 1) (hc₂ : c 2 = 2 - 1/(2 : ℝ)^s) :
    3 * (1 - (1/(2 : ℝ)^s)^2) * stationaryDirichletContrast p s =
      ∑' n : {n : ℕ // Odd n}, c (n.val % 3) * stationaryDirichletTerm p s n.val :=
  stationaryDirichletContrast_mul_eq_odd_weighted_of_even_profile hbound
    (shortcutStationaryProfile_double hp) hs c hc₀ hc₁ hc₂

/-- The genuine odd residue classes satisfy the exact inverse-square
balance. The only right-hand contribution is the odd affine correction. -/
theorem stationaryDirichletOddClasses_inverseSquare_balance {p : ℕ → ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) :
    7 * stationaryDirichletOddClass p 2 5 - 2 * stationaryDirichletOddClass p 2 1 -
        5 * stationaryDirichletOddClass p 2 3 =
      -5 * ∑' k : ℕ, stationaryDirichletTerm p 2 (2*k+1) *
        (1-shortcutSurvival 1 (2*k+1)) := by
  have hs : (1 : ℝ) < 2 := by norm_num
  obtain ⟨h1, h2⟩ := stationaryDirichlet_residues_one_two_of_even_profile hbound
    (shortcutStationaryProfile_double hp) hs
  have hO := stationaryDirichletOddSum_eq_classes hbound hs
  have hAll := stationaryDirichletSum_even_odd hbound hp hs
  have hContrast := stationaryDirichletContrast_eq hbound hp hs
  unfold stationaryDirichletContrast at hContrast
  norm_num [Real.rpow_two] at h1 h2 hAll hContrast
  linarith only [h1, h2, hO, hAll, hContrast]

#print axioms stationaryDirichletTerm_residue_two
#print axioms stationaryDirichletContrast_eq_odd_terms_sub_defect
#print axioms stationaryDirichletContrast_eq_of_single_odd_defect
#print axioms stationaryDirichletContrast_ge_neg_single_odd_defect
#print axioms shortcutDirichletAncestorProfile_defect
#print axioms stationaryDirichletContrast_ge_neg_odd_ancestor_cut
#print axioms stationaryDirichletContrast_eq
#print axioms stationaryDirichletContrast_two_neg
#print axioms stationaryDirichletContrast_threeHalves_pos
#print axioms noDivergentOrbit_iff_stationaryDirichletContrast_threeHalves_nonpos
#print axioms stationaryDirichletOddClasses_inverseSquare_balance
#print axioms stationaryDirichletOdd_weight_abs_summable
#print axioms stationaryDirichletContrast_mul_eq_odd_weighted
#print axioms stationaryDirichletContrast_mul_eq_odd_weighted_of_even_profile

end CollatzConjecture
