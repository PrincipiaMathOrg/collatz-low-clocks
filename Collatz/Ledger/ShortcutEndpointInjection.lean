import Collatz.Ledger.ShortcutSignedLogHeight
import Collatz.Ledger.ShortcutDyadicOddMean
import Collatz.Ledger.ShortcutSignedSourceAverage
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # The upper bound for new sources in the signed log-height argument -/

namespace CollatzConjecture

open Filter Finset Function

private theorem harmonic_dyadic_annulus_le_log_two (A : ℕ) (hA : 0 < A) :
    (∑ n ∈ Ioc A (2*A), (1 : ℝ) / (n : ℝ)) ≤ Real.log 2 := by
  have hAB : A ≤ 2*A := by omega
  have hB : 0 < 2*A := by omega
  have hE := Real.strictAnti_eulerMascheroniSeq'.antitone hAB
  simp only [Real.eulerMascheroniSeq', hA.ne', hB.ne', ite_false] at hE
  have haR : (0 : ℝ) < A := by exact_mod_cast hA
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) haR.ne'] at hE
  have hsplit : Icc 1 (2*A) = Icc 1 A ∪ Ioc A (2*A) := by
    ext n
    simp only [mem_Icc, mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Icc 1 A) (Ioc A (2*A)) := by
    refine disjoint_left.mpr ?_
    simp only [mem_Icc, mem_Ioc]
    omega
  have heq : (harmonic (2*A) : ℝ) = (harmonic A : ℝ) +
      ∑ n ∈ Ioc A (2*A), (1 : ℝ) / (n : ℝ) := by
    simpa [harmonic_eq_sum_Icc, one_div] using
      (congrArg (fun I : Finset ℕ => ∑ n ∈ I, (1 : ℝ) / (n : ℝ)) hsplit).trans
        (sum_union hd)
  linarith only [heq, hE]

private theorem shortcutOddCount_succ_le_add_one_for_injection (t n : ℕ) :
    shortcutOddCount (t+1) n ≤ shortcutOddCount t n + 1 := by
  rw [shortcutOddCount_add]
  simp only [shortcutOddCount]
  split <;> omega

private theorem shortcut_damped_log_height_le_count {t n : ℕ} (hn : 0 < n)
    (hnTop : n ≤ 2^(t+1)) :
    shortcutSurvival (t+1) n * (Real.log (shortcutStep^[t+1] n : ℝ) + 4/3) ≤
      Real.log 3 * ((shortcutOddCount t n : ℝ) + 1) + 7/3 := by
  let Q := shortcutPrefixCorrection (t+1) n
  have hQ : 0 ≤ Q := sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
  have hW : shortcutSurvival (t+1) n = Real.exp (-Q) := rfl
  have hWone : shortcutSurvival (t+1) n ≤ 1 := by
    rw [hW, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hWzero : 0 ≤ shortcutSurvival (t+1) n := by rw [hW]; positivity
  have hQbound : shortcutSurvival (t+1) n * Q ≤ 1 := by
    rw [hW, Real.exp_neg, inv_mul_eq_div]
    exact (div_le_one (Real.exp_pos Q)).mpr (by linarith only [Real.add_one_le_exp Q])
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnTR : (n : ℝ) ≤ (2 : ℝ)^(t+1) := by exact_mod_cast hnTop
  have hlogn := Real.log_le_log hnR hnTR
  rw [Real.log_pow] at hlogn
  have hlog := log_shortcutIterate_eq_parityDrift_add_correction hn (t+1)
  simp only [shortcutParityDrift, shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow] at hlog
  change _ = _ + (_ - _) + Q at hlog
  have hcnt : (shortcutOddCount (t+1) n : ℝ) ≤ (shortcutOddCount t n : ℝ) + 1 := by
    exact_mod_cast shortcutOddCount_succ_le_add_one_for_injection t n
  have hlog3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hcnt' := mul_le_mul_of_nonneg_right hcnt hlog3
  have hheight : Real.log (shortcutStep^[t+1] n : ℝ) + 4/3 ≤
      Real.log 3 * ((shortcutOddCount t n : ℝ) + 1) + 4/3 + Q := by
    linarith only [hlogn, hlog, hcnt']
  calc
    _ ≤ shortcutSurvival (t+1) n *
        (Real.log 3 * ((shortcutOddCount t n : ℝ) + 1) + 4/3 + Q) :=
      mul_le_mul_of_nonneg_left hheight hWzero
    _ = shortcutSurvival (t+1) n * (Real.log 3 * ((shortcutOddCount t n : ℝ) + 1) + 4/3) +
        shortcutSurvival (t+1) n * Q := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hWone
        (show 0 ≤ Real.log 3 * ((shortcutOddCount t n : ℝ) + 1) + 4/3 by positivity)
      linarith only [hh, hQbound]

/-- A centered absolute odd-count bound on the complete dyadic block controls
the finite contribution of the sources inserted at the next step. -/
theorem shortcutEndpointLogHeightNewSources_le_of_abs_centered (t : ℕ)
    (hspread : (∑ n ∈ Ioc (2^t) (2^(t+1)), |(shortcutOddCount t n : ℝ) - (t : ℝ)/2|) ≤
      (2 : ℝ)^t * Real.sqrt (t : ℝ)/2) :
    shortcutEndpointLogHeightNewSources t ≤
      Real.log 2 * (Real.log 3 * ((t : ℝ)/2 + 1) + 7/3) +
        Real.log 3 * Real.sqrt (t : ℝ)/2 := by
  let S := Ioc ((2 : ℕ)^t) (2^(t+1))
  let b := Real.log 3 * ((t : ℝ)/2 + 1) + 7/3
  let d := fun n => |(shortcutOddCount t n : ℝ) - (t : ℝ)/2|
  have hlog3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hpow : 0 < (2 : ℝ)^t := by positivity
  have hrecip : (∑ n ∈ S, (1 : ℝ)/(n : ℝ)) ≤ Real.log 2 := by
    simpa [S, pow_succ, Nat.mul_comm] using
      harmonic_dyadic_annulus_le_log_two (2^t) (by positivity)
  have hspread' : (∑ n ∈ S, d n) ≤ (2 : ℝ)^t * Real.sqrt (t : ℝ)/2 := hspread
  unfold shortcutEndpointLogHeightNewSources
  change (∑ n ∈ S, shortcutSurvival (t+1) n / (n : ℝ) *
    (Real.log (shortcutStep^[t+1] n : ℝ) + 4/3)) ≤ Real.log 2 * b + _
  rw [mul_comm (Real.log 2) b]
  calc
    _ ≤ ∑ n ∈ S, (b * (1 / (n : ℝ)) + Real.log 3 * d n / (2 : ℝ)^t) := by
      apply sum_le_sum
      intro n hn
      have hnLo := (mem_Ioc.mp hn).1
      have hnTop := (mem_Ioc.mp hn).2
      have hnPos : 0 < n := (pow_pos (by decide : 0 < (2 : ℕ)) _).trans hnLo
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hnPos
      have hnLoR : (2 : ℝ)^t ≤ n := by exact_mod_cast hnLo.le
      have hd : (shortcutOddCount t n : ℝ) - (t : ℝ)/2 ≤ d n := le_abs_self _
      have hdelta : Real.log 3 * ((shortcutOddCount t n : ℝ) + 1) + 7/3 ≤
          b + Real.log 3 * d n := by
        have h := mul_le_mul_of_nonneg_left hd hlog3
        dsimp [b]
        linarith only [h]
      have hh := div_le_div_of_nonneg_right ((shortcut_damped_log_height_le_count hnPos hnTop).trans hdelta) hnR.le
      have hrate := div_le_div_of_nonneg_left
        (show 0 ≤ Real.log 3 * d n by exact mul_nonneg hlog3 (abs_nonneg _)) hpow hnLoR
      calc
        _ ≤ (b + Real.log 3 * d n) / (n : ℝ) := by
          convert hh using 1
          ring
        _ = b * (1 / (n : ℝ)) + Real.log 3 * d n / (n : ℝ) := by ring
        _ ≤ _ := add_le_add (le_refl _) hrate
    _ = b * (∑ n ∈ S, (1 : ℝ) / (n : ℝ)) +
        Real.log 3 * (∑ n ∈ S, d n) / (2 : ℝ)^t := by
      rw [sum_add_distrib, ← mul_sum, ← sum_div, ← mul_sum]
    _ ≤ _ := by
      apply add_le_add (mul_le_mul_of_nonneg_left hrecip hb)
      calc
        Real.log 3 * (∑ n ∈ S, d n) / (2 : ℝ)^t ≤
            Real.log 3 * ((2 : ℝ)^t * Real.sqrt (t : ℝ)/2) / (2 : ℝ)^t :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hspread' hlog3) hpow.le
        _ = _ := by field_simp

private theorem sum_clock_eq_quadratic (M : ℕ) :
    (∑ t ∈ range M, (t : ℝ)) = ((M : ℝ)^2 - (M : ℝ))/2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- The new-source part of the weighted log-height argument has the required
asymptotic upper bound by dyadic parity coding alone. -/
theorem eventually_shortcutEndpointLogHeightNewSources_sum_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, shortcutEndpointLogHeight 0 +
      (∑ t ∈ range M, shortcutEndpointLogHeightNewSources t) ≤
        (Real.log 2 * Real.log 3 / 4 + ε) * (M : ℝ)^2 := by
  let c := Real.log 3 / 2
  let a := Real.log 2 * c
  let b := Real.log 2 * (Real.log 3 + 7/3)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hp (t : ℕ) : shortcutEndpointLogHeightNewSources t ≤ a*(t : ℝ)+b+c*Real.sqrt (t : ℝ) := by
    have h := shortcutEndpointLogHeightNewSources_le_of_abs_centered t
      (shortcutOddCount_upperBlock_abs_centered_le t)
    convert h using 1
    dsimp [a, b, c]
    ring
  let C := b + |shortcutEndpointLogHeight 0|
  let η := ε/(2*(c+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηc : c*η ≤ ε/2 := by
    have h : 2*(c+1)*η = ε := by dsimp [η]; field_simp
    linarith only [h, hη]
  obtain ⟨N, hN⟩ := exists_nat_ge (max (1/η^2) (2*C/ε))
  filter_upwards [eventually_ge_atTop (max N 1)] with M hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast ((le_max_right N 1).trans hM)
  have hMN : (N : ℝ) ≤ M := by exact_mod_cast ((le_max_left N 1).trans hM)
  have hMsq : 1 ≤ (M : ℝ) * η^2 :=
    (div_le_iff₀ (by positivity : 0 < η^2)).mp ((le_max_left _ _).trans (hN.trans hMN))
  have hroot : Real.sqrt (M : ℝ) ≤ η*(M : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    have h := mul_le_mul_of_nonneg_left hMsq (show 0 ≤ (M : ℝ) by positivity)
    nlinarith only [h]
  have hCM : 2*C ≤ (M : ℝ)*ε :=
    (div_le_iff₀ hε).mp ((le_max_right _ _).trans (hN.trans hMN))
  have hcm : c*Real.sqrt (M : ℝ) ≤ (ε/2)*(M : ℝ) := by
    have h := (mul_le_mul_of_nonneg_left hroot hc)
    have h' := mul_le_mul_of_nonneg_right hηc (Nat.cast_nonneg M)
    linarith only [h, h']
  have hs : (∑ t ∈ range M, shortcutEndpointLogHeightNewSources t) ≤
      a*(((M : ℝ)^2 - (M : ℝ))/2) + (M : ℝ)*(b+c*Real.sqrt (M : ℝ)) := by
    calc
      _ ≤ ∑ t ∈ range M, (a*(t : ℝ)+(b+c*Real.sqrt (M : ℝ))) := by
        apply sum_le_sum
        intro t ht
        have hmono : Real.sqrt (t : ℝ) ≤ Real.sqrt (M : ℝ) := by
          apply Real.sqrt_le_sqrt
          exact_mod_cast (mem_range.mp ht).le
        have hh := mul_le_mul_of_nonneg_left hmono hc
        linarith only [hp t, hh]
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_clock_eq_quadratic, sum_const,
          card_range, nsmul_eq_mul]
  have hCb : shortcutEndpointLogHeight 0 + (M : ℝ)*b ≤ (M : ℝ)*C := by
    have h := mul_le_mul_of_nonneg_right hM1 (abs_nonneg (shortcutEndpointLogHeight 0))
    dsimp [C]
    nlinarith only [h, le_abs_self (shortcutEndpointLogHeight 0)]
  have hrootM := mul_le_mul_of_nonneg_left hcm (Nat.cast_nonneg M)
  have hCMM := mul_le_mul_of_nonneg_right hCM (Nat.cast_nonneg M)
  have haM := mul_nonneg ha (Nat.cast_nonneg M)
  have hcoeff : a / 2 = Real.log 2 * Real.log 3 / 4 := by dsimp [a, c]; ring
  rw [← hcoeff]
  nlinarith only [hs, hCb, hrootM, hCMM, haM]

/-- A cofinal signed upper bound excludes divergence given the two explicit
lower bounds from precritical descent. The new-source bound is unconditional. -/
theorem noDivergentOrbit_of_precritical_and_cofinal_shortcutEndpointOddContrast
    (hhigh : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      (Real.log 3 / 4 - ε) * (M : ℝ)^2 ≤ ∑ t ∈ range M,
        (shortcutEndpointHarmonicSum t - harmonicSum (shortcutSurvival t) (2^(t/8))))
    (hheight : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      ((Real.log 3 / 2)^2 / 2 - ε) * (M : ℝ)^2 ≤ shortcutEndpointLogHeight M)
    (hsign : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ M ≥ N,
      (∑ t ∈ range M, shortcutEndpointOddContrast t) ≤ ε * (M : ℝ)^2) : NoDivergentOrbit :=
  noDivergentOrbit_of_cofinal_shortcutEndpointOddContrast hhigh hheight
    eventually_shortcutEndpointLogHeightNewSources_sum_le hsign

/-- The signed source criterion uses the two explicit descent floors,
an upper bound for the boundary, and the remaining interior sign estimate. -/
theorem noDivergentOrbit_of_precritical_and_cofinal_signedSourceTriangle
    (hhigh : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      (Real.log 3 / 4 - ε) * (M : ℝ)^2 ≤ ∑ t ∈ range M,
        (shortcutEndpointHarmonicSum t - harmonicSum (shortcutSurvival t) (2^(t/8))))
    (hheight : ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop,
      ((Real.log 3 / 2)^2 / 2 - ε) * (M : ℝ)^2 ≤ shortcutEndpointLogHeight M)
    (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, shortcutSignedSourceBoundary t ≤ ε)
    (hV : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ M ≥ N,
      (∑ t ∈ range M, ((M : ℝ) - 1 - (t : ℝ)) * shortcutSignedSourceContrast t) ≤ ε * (M : ℝ)^2) :
    NoDivergentOrbit :=
  noDivergentOrbit_of_precritical_and_cofinal_shortcutEndpointOddContrast hhigh hheight
    (cofinal_shortcutEndpointOddContrast_upper_of_signedSource_triangle hV
      (eventually_shortcutSignedSourceBoundary_triangle_upper_of_pointwise hB))

#print axioms shortcutEndpointLogHeightNewSources_le_of_abs_centered
#print axioms eventually_shortcutEndpointLogHeightNewSources_sum_le
#print axioms noDivergentOrbit_of_precritical_and_cofinal_shortcutEndpointOddContrast
#print axioms noDivergentOrbit_of_precritical_and_cofinal_signedSourceTriangle

end CollatzConjecture
