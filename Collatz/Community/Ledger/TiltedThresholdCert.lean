import Mathlib
import Collatz.Community.Ledger.TiltedCycleFloor
import Collatz.Community.Ledger.CycleFloorBridge

/-!
# Certified horizon thresholds for the tilted-moment theorems

`TiltedNoDivergence.noDivergentOrbit_of_tilted_moment` and
`CycleFloorBridge.collatz_of_tilted_moment_floor24` assume `hgap : α < γλ - ε`
(resp. `α < γ_c(2^24) λ - ε`).  Here the constants are certified:

* `log 2`, `log 3` to `±2·10⁻¹²` from the series `log (1 - x)` at `x = 1/4, 1/9`
  (`log 2 = -2 log(3/4) - log(8/9)`, `log 3 = -3 log(3/4) - 2 log(8/9)`);
* `p = log 2 / log 3 ∈ [0.6309297535702, 0.6309297535727]`, and `log p`, `log (1-p)` by the
  same series around `2/3` and `3/8`;
* `α ≤ 0.48807713210362`, `γ ≥ 0.05004447280133`, `γ_c(2^24) ≥ 0.05004446397453`.

Results: `alpha / gamma < 9.75287`, `alpha / gammaCycle (2^24) < 9.75287`, and for `λ ≥ 9.75287`
`α < γλ - 10⁻⁷` and `α < γ_c(2^24) λ - 10⁻⁸` (true margins `1.05·10⁻⁷`, `1.94·10⁻⁸` at λ = 9.75287).
Corollaries: the tilted-moment theorems with the only hypothesis `hR` at that explicit `ε`.
-/

namespace CollatzConjecture.TiltedThresholdCert

open Real Finset
open CollatzConjecture.TiltedSurvivalBound (p gamma)
open CollatzConjecture.TiltedFloorCollatz (alpha R)
open CollatzConjecture.TiltedCycleFloor (gammaCycle)
open CollatzConjecture (NoDivergentOrbit NoNontrivialCycle collatzStep)

/-- Series lower bound: `log (1 - x) ≥ -∑_{i<n} x^{i+1}/(i+1) - x^{n+1}/(1-x)` for `0 ≤ x < 1`. -/
theorem log_ge_series {x y c : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy : y = 1 - x) (n : ℕ)
    (hc : c ≤ -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x)) :
    c ≤ Real.log y := by
  have h := abs_log_sub_add_sum_range_le (show |x| < 1 by rwa [abs_of_nonneg hx0]) n
  rw [abs_of_nonneg hx0] at h
  have := (abs_le.mp h).1
  rw [hy]; linarith

/-- Series upper bound: `log (1 - x) ≤ -∑_{i<n} x^{i+1}/(i+1) + x^{n+1}/(1-x)` for `0 ≤ x < 1`. -/
theorem log_le_series {x y c : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy : y = 1 - x) (n : ℕ)
    (hc : -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) ≤ c) :
    Real.log y ≤ c := by
  have h := abs_log_sub_add_sum_range_le (show |x| < 1 by rwa [abs_of_nonneg hx0]) n
  rw [abs_of_nonneg hx0] at h
  have := (abs_le.mp h).2
  rw [hy]; linarith

theorem log34_lo : (-0.2876820724520699 : ℝ) ≤ Real.log (3 / 4) :=
  log_ge_series (x := 1 / 4) (by norm_num) (by norm_num) (by norm_num) 20
    (by norm_num [Finset.sum_range_succ])

theorem log34_hi : Real.log (3 / 4) ≤ (-0.2876820724514635 : ℝ) :=
  log_le_series (x := 1 / 4) (by norm_num) (by norm_num) (by norm_num) 20
    (by norm_num [Finset.sum_range_succ])

theorem log89_lo : (-0.1177830356564292 : ℝ) ≤ Real.log (8 / 9) :=
  log_ge_series (x := 1 / 9) (by norm_num) (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ])

theorem log89_hi : Real.log (8 / 9) ≤ (-0.1177830356563307 : ℝ) :=
  log_le_series (x := 1 / 9) (by norm_num) (by norm_num) (by norm_num) 13
    (by norm_num [Finset.sum_range_succ])

theorem log34_eq : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

theorem log89_eq : Real.log (8 / 9) = 3 * Real.log 2 - 2 * Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
  push_cast; ring

theorem log2_lo : (0.69314718055925 : ℝ) ≤ Real.log 2 := by
  linarith [log34_hi, log89_hi, log34_eq, log89_eq]
theorem log2_hi : Real.log 2 ≤ (0.69314718056057 : ℝ) := by
  linarith [log34_lo, log89_lo, log34_eq, log89_eq]
theorem log3_lo : (1.09861228866705 : ℝ) ≤ Real.log 3 := by
  linarith [log34_hi, log89_hi, log34_eq, log89_eq]
theorem log3_hi : Real.log 3 ≤ (1.09861228866907 : ℝ) := by
  linarith [log34_lo, log89_lo, log34_eq, log89_eq]

theorem p_eq : p = Real.log 2 / Real.log 3 := rfl

theorem p_lo : (0.6309297535702 : ℝ) ≤ p := by
  have h3 : 0 < Real.log 3 := by linarith [log3_lo]
  rw [p_eq, le_div_iff₀ h3]; nlinarith [log2_lo, log3_hi]

theorem p_hi : p ≤ (0.6309297535727 : ℝ) := by
  have h3 : 0 < Real.log 3 := by linarith [log3_lo]
  rw [p_eq, div_le_iff₀ h3]; nlinarith [log2_hi, log3_lo]

theorem log_two_thirds_mul {y : ℝ} (hy : 0 < y) :
    Real.log (2 / 3 * y) = Real.log 2 - Real.log 3 + Real.log y := by
  rw [Real.log_mul (by norm_num) hy.ne', Real.log_div (by norm_num) (by norm_num)]

theorem log_three_eighths_mul {y : ℝ} (hy : 0 < y) :
    Real.log (3 / 8 * y) = Real.log 3 - 3 * Real.log 2 + Real.log y := by
  rw [Real.log_mul (by norm_num) hy.ne', Real.log_div (by norm_num) (by norm_num),
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  push_cast; ring

theorem logp_lo : (-0.46056074820202 : ℝ) ≤ Real.log p := by
  have hs : (-0.0550956400922 : ℝ) ≤ Real.log (3 / 2 * 0.6309297535702) :=
    log_ge_series (x := 1 - 3 / 2 * 0.6309297535702) (by norm_num) (by norm_num) (by ring) 11
      (by norm_num [Finset.sum_range_succ])
  have e := log_two_thirds_mul (y := 3 / 2 * (0.6309297535702 : ℝ)) (by norm_num)
  rw [show (2 / 3 * (3 / 2 * 0.6309297535702) : ℝ) = 0.6309297535702 by norm_num] at e
  have hm := Real.log_le_log (by norm_num) p_lo
  linarith [log2_lo, log3_hi]

theorem logp_hi : Real.log p ≤ (-0.4605607481946 : ℝ) := by
  have hs : Real.log (3 / 2 * 0.6309297535727) ≤ (-0.0550956400882 : ℝ) :=
    log_le_series (x := 1 - 3 / 2 * 0.6309297535727) (by norm_num) (by norm_num) (by ring) 11
      (by norm_num [Finset.sum_range_succ])
  have e := log_two_thirds_mul (y := 3 / 2 * (0.6309297535727 : ℝ)) (by norm_num)
  rw [show (2 / 3 * (3 / 2 * 0.6309297535727) : ℝ) = 0.6309297535727 by norm_num] at e
  have hm := Real.log_le_log (by linarith [p_lo]) p_hi
  linarith [log2_hi, log3_lo]

theorem log1p_lo : (-0.996768283341 : ℝ) ≤ Real.log (1 - p) := by
  have hs : (-0.0159390303263 : ℝ) ≤ Real.log (8 / 3 * (1 - 0.6309297535727)) :=
    log_ge_series (x := 1 - 8 / 3 * (1 - 0.6309297535727)) (by norm_num) (by norm_num) (by ring) 8
      (by norm_num [Finset.sum_range_succ])
  have e := log_three_eighths_mul (y := 8 / 3 * (1 - (0.6309297535727 : ℝ))) (by norm_num)
  rw [show (3 / 8 * (8 / 3 * (1 - 0.6309297535727)) : ℝ) = 1 - 0.6309297535727 by norm_num] at e
  have hm := Real.log_le_log (by norm_num) (show (1 - 0.6309297535727 : ℝ) ≤ 1 - p by
    linarith [p_hi])
  linarith [log2_hi, log3_lo]

theorem log1p_hi : Real.log (1 - p) ≤ (-0.996768283328 : ℝ) := by
  have hs : Real.log (8 / 3 * (1 - 0.6309297535702)) ≤ (-0.0159390303194 : ℝ) :=
    log_le_series (x := 1 - 8 / 3 * (1 - 0.6309297535702)) (by norm_num) (by norm_num) (by ring) 8
      (by norm_num [Finset.sum_range_succ])
  have e := log_three_eighths_mul (y := 8 / 3 * (1 - (0.6309297535702 : ℝ))) (by norm_num)
  rw [show (3 / 8 * (8 / 3 * (1 - 0.6309297535702)) : ℝ) = 1 - 0.6309297535702 by norm_num] at e
  have hm := Real.log_le_log (by linarith [p_hi]) (show 1 - p ≤ (1 - 0.6309297535702 : ℝ) by
    linarith [p_lo])
  linarith [log2_lo, log3_hi]

theorem alpha_eq : alpha = Real.log (p / (1 - p)) / Real.log 3 := rfl

theorem gamma_eq :
    gamma = 1 + (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 := rfl

theorem gammaCycle_eq (N : ℕ) :
    gammaCycle N = gamma - alpha * p * Real.logb 2 (1 + 1 / (3 * (N : ℝ))) := rfl

/-- `α ≤ 0.48807713210362` (true value `0.48807713209387…`). -/
theorem alpha_hi : alpha ≤ (0.48807713210362 : ℝ) := by
  have hp0 : 0 < p := by linarith [p_lo]
  have hp1 : 0 < 1 - p := by linarith [p_hi]
  have h3 : 0 < Real.log 3 := by linarith [log3_lo]
  rw [alpha_eq, Real.log_div hp0.ne' hp1.ne', div_le_iff₀ h3]
  nlinarith [logp_hi, log1p_lo, log3_lo]

theorem alpha_nonneg' : 0 ≤ alpha := CollatzConjecture.TiltedFloorCollatz.alpha_nonneg

/-- `γ ≥ 0.05004447280133` (true value `0.05004447281166…`). -/
theorem gamma_lo : (0.05004447280133 : ℝ) ≤ gamma := by
  have h2 : 0 < Real.log 2 := by linarith [log2_lo]
  have hp0 : 0 ≤ p := by linarith [p_lo]
  have hp1 : 0 ≤ 1 - p := by linarith [p_hi]
  have t1 : (0.6309297535727 : ℝ) * (-0.46056074820202) ≤ p * Real.log p := by
    nlinarith [mul_nonneg hp0 (sub_nonneg.2 logp_lo),
      mul_nonneg (sub_nonneg.2 p_hi) (show (0 : ℝ) ≤ 0.46056074820202 by norm_num)]
  have t2 : (1 - 0.6309297535702 : ℝ) * (-0.996768283341) ≤ (1 - p) * Real.log (1 - p) := by
    nlinarith [mul_nonneg hp1 (sub_nonneg.2 log1p_lo),
      mul_nonneg (sub_nonneg.2 p_lo) (show (0 : ℝ) ≤ 0.99676828334088 by norm_num)]
  have hq : (0.05004447280133 - 1 : ℝ) ≤
      (p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 := by
    rw [le_div_iff₀ h2]
    nlinarith [log2_lo, mul_nonneg (sub_nonneg.2 log2_lo)
      (show (0 : ℝ) ≤ 1 - 0.05004447280133 by norm_num)]
  rw [gamma_eq]; linarith

/-- `γ_c(2^24) ≥ 0.05004446397453` (true value `0.05004446398487…`). -/
theorem gammaCycle24_lo : (0.05004446397453 : ℝ) ≤ gammaCycle (2 ^ 24) := by
  have h2 : 0 < Real.log 2 := by linarith [log2_lo]
  set d : ℝ := 1 / (3 * ((2 ^ 24 : ℕ) : ℝ)) with hd
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hdv : d = 1 / 50331648 := by rw [hd]; norm_num
  have hL0 : 0 ≤ Real.log (1 + d) := Real.log_nonneg (by linarith)
  have hL1 : Real.log (1 + d) ≤ d := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + d by linarith); linarith
  have hb0 : 0 ≤ Real.logb 2 (1 + d) := by rw [Real.logb]; positivity
  have hb1 : Real.logb 2 (1 + d) ≤ d / 0.69314718055925 := by
    rw [Real.logb, div_le_div_iff₀ h2 (by norm_num)]
    calc Real.log (1 + d) * 0.69314718055925 ≤ d * 0.69314718055925 :=
          mul_le_mul_of_nonneg_right hL1 (by norm_num)
      _ ≤ d * Real.log 2 := mul_le_mul_of_nonneg_left log2_lo hd0
  have hp0 : 0 ≤ p := by linarith [p_lo]
  have hap : alpha * p ≤ 0.48807713210362 * 0.6309297535727 :=
    mul_le_mul alpha_hi p_hi hp0 (by norm_num)
  have hap0 : 0 ≤ alpha * p := mul_nonneg alpha_nonneg' hp0
  have hprod : alpha * p * Real.logb 2 (1 + d) ≤
      0.48807713210362 * 0.6309297535727 * (d / 0.69314718055925) :=
    mul_le_mul hap hb1 hb0 (by norm_num)
  rw [gammaCycle_eq]
  rw [hdv] at hprod
  have := gamma_lo
  norm_num at hprod ⊢
  linarith

theorem gamma_pos' : 0 < gamma := by linarith [gamma_lo]

theorem gammaCycle24_pos : 0 < gammaCycle (2 ^ 24) :=
  lt_of_lt_of_le (by norm_num) gammaCycle24_lo

/-- **Certified horizon (divergence half).** For `λ ≥ 9.75287`, `α < γλ - 10⁻⁷`. -/
theorem hgap_div {lam : ℝ} (hlam : 9.75287 ≤ lam) : alpha < gamma * lam - 1 / 10 ^ 7 := by
  have := mul_le_mul gamma_lo hlam (by norm_num) gamma_pos'.le
  nlinarith [alpha_hi]

/-- **Certified horizon (cycle half, floor `2^24`).** For `λ ≥ 9.75287`, `α < γ_c(2^24) λ - 10⁻⁸`. -/
theorem hgap_cyc {lam : ℝ} (hlam : 9.75287 ≤ lam) :
    alpha < gammaCycle (2 ^ 24) * lam - 1 / 10 ^ 8 := by
  have := mul_le_mul gammaCycle24_lo hlam (by norm_num) gammaCycle24_pos.le
  nlinarith [alpha_hi]

/-- `10⁻⁸ ≤ 10⁻⁷`, so the cycle gap also gives the divergence gap at `ε = 10⁻⁸`. -/
theorem hgap_div8 {lam : ℝ} (hlam : 9.75287 ≤ lam) : alpha < gamma * lam - 1 / 10 ^ 8 := by
  have := hgap_div hlam; linarith

/-- For `λ ≥ 9.7529`, `α < γ_c(2^24) λ - 10⁻⁶` (comfortable margin). -/
theorem hgap_cyc6 {lam : ℝ} (hlam : 9.7529 ≤ lam) :
    alpha < gammaCycle (2 ^ 24) * lam - 1 / 10 ^ 6 := by
  have := mul_le_mul gammaCycle24_lo hlam (by norm_num) gammaCycle24_pos.le
  nlinarith [alpha_hi]

theorem alpha_div_gamma_lt : alpha / gamma < 9.75287 := by
  rw [div_lt_iff₀ gamma_pos']; have := hgap_div (le_refl (9.75287 : ℝ)); linarith

theorem alpha_div_gammaCycle24_lt : alpha / gammaCycle (2 ^ 24) < 9.75287 := by
  rw [div_lt_iff₀ gammaCycle24_pos]; have := hgap_cyc (le_refl (9.75287 : ℝ)); linarith

theorem exists_eps_div {lam : ℝ} (hlam : 9.75287 ≤ lam) :
    ∃ ε > 0, alpha < gamma * lam - ε := ⟨1 / 10 ^ 7, by norm_num, hgap_div hlam⟩

theorem exists_eps_cyc {lam : ℝ} (hlam : 9.75287 ≤ lam) :
    ∃ ε > 0, alpha < gammaCycle (2 ^ 24) * lam - ε := ⟨1 / 10 ^ 8, by norm_num, hgap_cyc hlam⟩

/-- **No divergent orbit** from the tilted moment at `λ ≥ 9.75287`, `ε = 10⁻⁷`. -/
theorem noDivergentOrbit_of_tilted_moment_9_75287 {lam : ℝ} (hlam : 9.75287 ≤ lam)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (1 / 10 ^ 7 * (K : ℝ))) :
    NoDivergentOrbit :=
  TiltedNoDivergence.noDivergentOrbit_of_tilted_moment (by linarith) (hgap_div hlam) hR

/-- **No nontrivial cycle** from the tilted moment at `λ ≥ 9.75287`, `ε = 10⁻⁸` (floor `2^24`). -/
theorem noNontrivialCycle_of_tilted_moment_9_75287 {lam : ℝ} (hlam : 9.75287 ≤ lam)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (1 / 10 ^ 8 * (K : ℝ))) :
    NoNontrivialCycle :=
  CycleFloorBridge.noNontrivialCycle_of_tilted_moment_floor24 (by linarith) (hgap_cyc hlam) hR

/-- **Tilted moment at `λ ≥ 9.75287`, `ε = 10⁻⁸` ⇒ every positive integer reaches `1`.** -/
theorem collatz_of_tilted_moment_9_75287 {lam : ℝ} (hlam : 9.75287 ≤ lam)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (1 / 10 ^ 8 * (K : ℝ)))
    (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 :=
  CycleFloorBridge.collatz_of_tilted_moment_floor24 (by linarith) (hgap_cyc hlam) hR n hn

/-- The same at exactly `λ = 9.75287`. -/
theorem collatz_of_tilted_moment_at_9_75287
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀,
      R ⌊(9.75287 : ℝ) * K⌋₊ K ≤ (2 : ℝ) ^ (1 / 10 ^ 8 * (K : ℝ)))
    (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_tilted_moment_9_75287 le_rfl hR n hn

/-- Comfortable-margin variant: `λ ≥ 9.7529`, `ε = 10⁻⁶`. -/
theorem collatz_of_tilted_moment_9_7529 {lam : ℝ} (hlam : 9.7529 ≤ lam)
    (hR : ∃ K₀ : ℕ, ∀ K ≥ K₀, R ⌊lam * K⌋₊ K ≤ (2 : ℝ) ^ (1 / 10 ^ 6 * (K : ℝ)))
    (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 :=
  CycleFloorBridge.collatz_of_tilted_moment_floor24 (by linarith) (hgap_cyc6 hlam) hR n hn

#print axioms alpha_div_gamma_lt
#print axioms alpha_div_gammaCycle24_lt
#print axioms hgap_cyc
#print axioms hgap_cyc6
#print axioms hgap_div
#print axioms noDivergentOrbit_of_tilted_moment_9_75287
#print axioms noNontrivialCycle_of_tilted_moment_9_75287
#print axioms collatz_of_tilted_moment_9_75287
#print axioms collatz_of_tilted_moment_at_9_75287
#print axioms collatz_of_tilted_moment_9_7529

end CollatzConjecture.TiltedThresholdCert
