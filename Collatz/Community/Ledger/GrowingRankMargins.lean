import Mathlib
import Collatz.Community.Ledger.RankDifferenceLogBounds

/-! Derived numerical margins and an explicit uniform threshold for growing rank-profile exclusions. -/


namespace CollatzConjecture.GrowingRankBudget

theorem exists_dyadic_root (n : ℕ) (hn : 0 < n) :
    ∃ ω : ℝ, 1 < ω ∧ ω ^ n = 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨(2 : ℝ) ^ (1 / (n : ℝ)), ?_, ?_⟩
  · exact Real.one_lt_rpow (by norm_num) (by positivity)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp [hnpos.ne']

/-- A deliberately generous block length works for every height and stencil order. -/
theorem block_strict (m h L : ℕ) :
    ((2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ h) * ((4 / 3 : ℚ) ^ L - 1) <
      (3 : ℚ) ^ (m + h + L + 2) := by
  have hbase : (4 / 3 : ℚ) ^ L ≤ (3 : ℚ) ^ L :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) L
  have hsub : (4 / 3 : ℚ) ^ L - 1 < (3 : ℚ) ^ L := by linarith
  have htwo : (2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ h ≤
      (3 : ℚ) ^ (m + h + 1) := by
    rw [← pow_add]
    have he : m + 1 + h = m + h + 1 := by omega
    rw [he]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    ((2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ h) * ((4 / 3 : ℚ) ^ L - 1) <
        ((2 : ℚ) ^ (m + 1) * (2 : ℚ) ^ h) * (3 : ℚ) ^ L :=
      mul_lt_mul_of_pos_left hsub (by positivity)
    _ ≤ (3 : ℚ) ^ (m + h + 1) * (3 : ℚ) ^ L :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ < (3 : ℚ) ^ (m + h + L + 2) := by
      rw [← pow_add]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- Taking stencil order h+M absorbs the dyadic height 2^h uniformly. -/
theorem height_budget {n h M : ℕ} {c τ : ℝ}
    (hn : 2 ≤ n) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hM : τ + 2 ≤ (M : ℝ)) (hperiod : 1 ≤ 3 * c * (n : ℝ)) :
    (2 : ℝ) ^ h * (n : ℝ) ^ τ ≤
      3 * c * (n : ℝ) ^ (h + M - 1) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hM1 : 1 ≤ M := by exact_mod_cast (show (1 : ℝ) ≤ M by linarith)
  have hexp : τ + 1 ≤ ((M - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hM1, Nat.cast_one]
    linarith
  have hpow : (n : ℝ) ^ τ * n ≤ (n : ℝ) ^ (M - 1) := by
    calc
      (n : ℝ) ^ τ * n = (n : ℝ) ^ (τ + 1) := (Real.rpow_add_one hnpos.ne' τ).symm
      _ ≤ (n : ℝ) ^ ((M - 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hexp
      _ = (n : ℝ) ^ (M - 1) := Real.rpow_natCast _ _
  have hsmall : (n : ℝ) ^ τ ≤ 3 * c * (n : ℝ) ^ (M - 1) := by
    calc
      (n : ℝ) ^ τ ≤ (3 * c * n) * (n : ℝ) ^ τ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hperiod
          (Real.rpow_nonneg hnpos.le τ)
      _ = (3 * c) * ((n : ℝ) ^ τ * n) := by ring
      _ ≤ (3 * c) * (n : ℝ) ^ (M - 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  have htwo : (2 : ℝ) ^ h ≤ (n : ℝ) ^ h :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) h
  have he : h + M - 1 = h + (M - 1) := by omega
  calc
    (2 : ℝ) ^ h * (n : ℝ) ^ τ ≤ (n : ℝ) ^ h * (n : ℝ) ^ τ :=
      mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hnpos.le τ)
    _ ≤ (n : ℝ) ^ h * (3 * c * (n : ℝ) ^ (M - 1)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = 3 * c * (n : ℝ) ^ (h + M - 1) := by rw [he, pow_add]; ring

#print axioms block_strict
#print axioms height_budget
#print axioms exists_dyadic_root

end CollatzConjecture.GrowingRankBudget


namespace CollatzConjecture.GrowingRankMargins

noncomputable def theta (tau eps : ℝ) : ℝ := 1 - (tau + 1) * eps
noncomputable def separationScale (c tau : ℝ) : ℝ := c / (4 : ℝ) ^ tau
noncomputable def logScale (t : ℝ) : ℝ := 4 + 4 / t

theorem margin_of_growth_conditions
    {n h L M width : ℕ} {c tau eps Λ : ℝ}
    (hn : 2 ≤ n) (hc : 0 < c) (htau : 0 ≤ tau)
    (hθ : 0 < theta tau eps)
    (hheight : (h : ℝ) + L ≤ (n : ℝ) ^ eps)
    (hM : ((M + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ eps)
    (hwidth : (width : ℝ) ≤ separationScale c tau / 4 *
      (n : ℝ) ^ (1 - tau * eps))
    (hthreshold : 4 * logScale (theta tau eps) / separationScale c tau ≤
      (n : ℝ) ^ (theta tau eps / 2))
    (hΛ : |Λ| ≤ (1 + Real.log n) / 3) :
    ∀ d : ℕ, 0 < d → d < L + ((h + M) + h + L + 2) →
      (((width + ((h + M) - 1) : ℕ) : ℝ) * Real.log 2 + (d : ℝ) * |Λ|) <
        (n : ℝ) * (c / (d : ℝ) ^ tau) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let r : ℝ := (n : ℝ) ^ eps
  let t : ℝ := (n : ℝ) ^ (theta tau eps / 2)
  let B : ℝ := separationScale c tau
  let C : ℝ := logScale (theta tau eps)
  have hrpos : 0 < r := Real.rpow_pos_of_pos hnpos eps
  have htpos : 0 < t := Real.rpow_pos_of_pos hnpos _
  have hBpos : 0 < B := by dsimp [B, separationScale]; positivity
  have hCpos : 0 < C := by dsimp [C, logScale]; positivity
  have ht1 : 1 ≤ t := Real.one_le_rpow hn1 (by positivity)
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hlogn : Real.log n ≤ t / (theta tau eps / 2) :=
    Real.log_le_rpow_div hnpos.le (by positivity)
  have hcoef : 2 * Real.log 2 + (4 / 3 : ℝ) * (1 + Real.log n) ≤ C * t := by
    calc
      _ ≤ 2 * t + (4 / 3 : ℝ) * (t + t / (theta tau eps / 2)) := by
        linarith [hlog2.trans ht1]
      _ = (10 / 3 + 8 / (3 * theta tau eps)) * t := by
        field_simp [ne_of_gt hθ]
        ring
      _ ≤ C * t := by
        apply mul_le_mul_of_nonneg_right _ htpos.le
        dsimp [C, logScale]
        field_simp [ne_of_gt hθ]
        nlinarith
  have hm : ((h + M : ℕ) : ℝ) ≤ 2 * r := by
    dsimp [r] at *
    push_cast at hM ⊢
    have hLnonneg : (0 : ℝ) ≤ L := by positivity
    linarith
  have hmminus : (((h + M) - 1 : ℕ) : ℝ) ≤ 2 * r :=
    (Nat.cast_le.mpr (Nat.sub_le (h + M) 1)).trans hm
  have hscale : r * t * t = (n : ℝ) ^ (1 - tau * eps) := by
    dsimp [r, t]
    rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
    congr 1
    dsimp [theta]
    ring
  have hCt : C ≤ B / 4 * t := by
    have hh : 4 * C / B ≤ t := hthreshold
    have hh' := (div_le_iff₀ hBpos).mp hh
    nlinarith
  have herror_scale : r * (C * t) ≤ B / 4 * (n : ℝ) ^ (1 - tau * eps) := by
    rw [← hscale]
    nlinarith [mul_le_mul_of_nonneg_left hCt (mul_nonneg hrpos.le htpos.le)]
  intro d hd hshort
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdle : (d : ℝ) ≤ 4 * r := by
    have hs : (d : ℝ) < L + ((h + M) + h + L + 2 : ℕ) := by exact_mod_cast hshort
    push_cast at hs
    have hM' : (M : ℝ) + 2 ≤ r := by simpa [r] using hM
    linarith
  have herror : (((h + M) - 1 : ℕ) : ℝ) * Real.log 2 +
      (d : ℝ) * |Λ| ≤ B / 4 * (n : ℝ) ^ (1 - tau * eps) := by
    calc
      _ ≤ (2 * r) * Real.log 2 + (4 * r) * ((1 + Real.log n) / 3) := by
        gcongr
      _ = r * (2 * Real.log 2 + (4 / 3 : ℝ) * (1 + Real.log n)) := by ring
      _ ≤ r * (C * t) := mul_le_mul_of_nonneg_left hcoef hrpos.le
      _ ≤ _ := herror_scale
  have hsmall : (((width + ((h + M) - 1) : ℕ) : ℝ) * Real.log 2 +
      (d : ℝ) * |Λ|) ≤ B / 2 * (n : ℝ) ^ (1 - tau * eps) := by
    push_cast
    have hwlog : (width : ℝ) * Real.log 2 ≤ B / 4 * (n : ℝ) ^ (1 - tau * eps) := by
      calc
        _ ≤ (width : ℝ) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg width)
        _ ≤ _ := hwidth
    linarith
  have hpowd : (d : ℝ) ^ tau ≤ (4 : ℝ) ^ tau * (n : ℝ) ^ (eps * tau) := by
    calc
      _ ≤ (4 * r) ^ tau := Real.rpow_le_rpow hdpos.le hdle htau
      _ = _ := by rw [Real.mul_rpow (by norm_num) hrpos.le, ← Real.rpow_mul hnpos.le]
  have hlow : B * (n : ℝ) ^ (1 - tau * eps) ≤ (n : ℝ) * (c / (d : ℝ) ^ tau) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hdpos tau)).mpr
    have hp := mul_le_mul_of_nonneg_left hpowd
      (mul_nonneg hBpos.le (Real.rpow_nonneg hnpos.le (1 - tau * eps)))
    calc
      _ ≤ (B * (n : ℝ) ^ (1 - tau * eps)) *
          ((4 : ℝ) ^ tau * (n : ℝ) ^ (eps * tau)) := hp
      _ = (n : ℝ) * c := by
        have hpow : (n : ℝ) ^ (1 - tau * eps) * (n : ℝ) ^ (eps * tau) = n := by
          rw [← Real.rpow_add hnpos,
            show (1 - tau * eps) + eps * tau = 1 by ring, Real.rpow_one]
        calc
          _ = (B * (4 : ℝ) ^ tau) *
              ((n : ℝ) ^ (1 - tau * eps) * (n : ℝ) ^ (eps * tau)) := by ring
          _ = c * n := by
            rw [hpow]
            dsimp [B, separationScale]
            field_simp
          _ = _ := by ring
  exact hsmall.trans_lt ((by nlinarith [Real.rpow_pos_of_pos hnpos (1 - tau * eps)] :
    B / 2 * (n : ℝ) ^ (1 - tau * eps) < B * (n : ℝ) ^ (1 - tau * eps)).trans_le hlow)

/-- The actual logarithmic form's harmonic control certifies the entire
modular-separation margin; it is not supplied as a separate hypothesis. -/
theorem modularSeparation_of_growth_conditions
    {k s h L M width : ℕ} {c tau eps : ℝ}
    (hn : 2 ≤ k + 1) (hc : 0 < c) (htau : 0 ≤ tau)
    (hθ : 0 < theta tau eps)
    (hheight : (h : ℝ) + L ≤ ((k + 1 : ℕ) : ℝ) ^ eps)
    (hM : ((M + 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ eps)
    (hwidth : (width : ℝ) ≤ separationScale c tau / 4 *
      ((k + 1 : ℕ) : ℝ) ^ (1 - tau * eps))
    (hthreshold : 4 * logScale (theta tau eps) / separationScale c tau ≤
      ((k + 1 : ℕ) : ℝ) ^ (theta tau eps / 2))
    (hΛ : |(s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3| ≤
      (1 + Real.log ((k + 1 : ℕ) : ℝ)) / 3)
    (hform : ∀ b d : ℕ, 0 < d →
      c / (d : ℝ) ^ tau ≤ |(b : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3|) :
    RankIntervals.ModularSeparation k s (width + ((h + M) - 1))
      (L + ((h + M) + h + L + 2)) := by
  apply RankDifferenceSupport.modularSeparation_of_log_bounds
    (fun d => c / (d : ℝ) ^ tau)
  · intro d hd _ b
    exact hform b d hd
  · exact margin_of_growth_conditions hn hc htau hθ hheight hM hwidth hthreshold hΛ

#print axioms margin_of_growth_conditions
#print axioms modularSeparation_of_growth_conditions

end CollatzConjecture.GrowingRankMargins


namespace CollatzConjecture.GrowingDiscrepancyThresholds

open Filter

/-- Positive powers of a natural period eventually exceed any fixed real budget. -/
theorem eventually_rpow_ge {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K ≤ (n : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop K)

/-- The finite numerical margins need only positivity of the indicated power exponents. -/
theorem eventually_conditions {c B C tau eps theta : ℝ}
    (hc : 0 < c) (hB : 0 < B) (heps : 0 < eps) (heps1 : eps < 1)
    (htheta : 0 < theta) (hpower : 0 < 1 - tau * eps) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ (M + 2 : ℕ) ≤ (n : ℝ) ^ eps ∧
      4 * C / B ≤ (n : ℝ) ^ (theta / 2) ∧
      4 * (n : ℝ) ^ eps < (n : ℝ) ∧
      1 ≤ 3 * c * (n : ℝ) ∧
      1 ≤ (B / 4) * (n : ℝ) ^ (1 - tau * eps) := by
  have h3c : 0 < 3 * c := by positivity
  have hlin : ∀ᶠ n : ℕ in atTop, 1 / (3 * c) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / (3 * c)))
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_rpow_ge heps (M + 2 : ℕ),
    eventually_rpow_ge (by linarith : 0 < theta / 2) (4 * C / B),
    eventually_rpow_ge (by linarith : 0 < 1 - eps) 8, hlin,
    eventually_rpow_ge hpower (4 / B)] with n hn hM hCB hEight hlinear hlast
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnpow : (0 : ℝ) < (n : ℝ) ^ eps := Real.rpow_pos_of_pos hnpos _
  have hmul : (n : ℝ) ^ eps * (n : ℝ) ^ (1 - eps) = n := by
    rw [← Real.rpow_add hnpos]
    simp only [add_sub_cancel, Real.rpow_one]
  have hlarge : 4 * (n : ℝ) ^ eps < n := by
    have hh := mul_le_mul_of_nonneg_left hEight hnpow.le
    nlinarith
  have hlinear' : (1 : ℝ) ≤ 3 * c * n := by
    have hh := (div_le_iff₀ h3c).mp hlinear
    nlinarith
  have hlast' : (1 : ℝ) ≤ (B / 4) * (n : ℝ) ^ (1 - tau * eps) := by
    have hh := (div_le_iff₀ hB).mp hlast
    nlinarith
  exact ⟨hn, hM, hCB, hlarge, hlinear', hlast'⟩

/-- All finite period conditions hold eventually for the campaign's chosen constants.
This is an elementary growth statement and assumes no logarithmic lower-bound theorem.

A concrete sufficient real threshold is the maximum of
`2`, `(M+2)^(1/eps)`, `(4*C/B)^(2/theta)`,
`8^(1/(1-eps))`, `1/(3*c)`, and `(4/B)^(1/(1-tau*eps))`.
Every natural period above its ceiling (in particular, ceiling plus one) suffices.
All inverse exponents are positive. Monotonicity of positive real powers gives
the three power budgets and `8 ≤ n^(1-eps)`; multiplying the latter by
`n^eps > 0` gives `4*n^eps < n`. Multiplication by `3*c` and `B/4`
gives the last two budgets. No threshold depends on the allowed `h,L`. -/
theorem eventually_period_conditions {c tau eps : ℝ}
    (hc : 0 < c) (htau : 0 ≤ tau) (heps : 0 < eps)
    (htheta : 0 < 1 - (tau + 1) * eps) (M : ℕ) :
    let theta := 1 - (tau + 1) * eps
    let B := c / (4 : ℝ) ^ tau
    let C := 4 + 4 / theta
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ (M + 2 : ℕ) ≤ (n : ℝ) ^ eps ∧
      4 * C / B ≤ (n : ℝ) ^ (theta / 2) ∧
      4 * (n : ℝ) ^ eps < (n : ℝ) ∧
      1 ≤ 3 * c * (n : ℝ) ∧
      1 ≤ (B / 4) * (n : ℝ) ^ (1 - tau * eps) := by
  have heps1 : eps < 1 := by nlinarith [mul_nonneg htau heps.le]
  have hp : 0 < 1 - tau * eps := by nlinarith
  exact eventually_conditions hc (by positivity) heps heps1 htheta hp M

/-- An explicit real period budget, independent of the allowed height and block length. -/
noncomputable def realThreshold (c B C tau eps theta : ℝ) (M : ℕ) : ℝ :=
  max 2 (max (((M + 2 : ℕ) : ℝ) ^ (1 / eps))
    (max ((4 * C / B) ^ (2 / theta))
      (max ((8 : ℝ) ^ (1 / (1 - eps)))
        (max (1 / (3 * c)) ((4 / B) ^ (1 / (1 - tau * eps)))))))

/-- Rounding upward and adding one gives a natural period threshold. -/
noncomputable def threshold (c B C tau eps theta : ℝ) (M : ℕ) : ℕ :=
  ⌈realThreshold c B C tau eps theta M⌉₊ + 1

theorem rpow_ge_of_ge_root {x K a : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K)
    (ha : 0 < a) (hroot : K ^ (1 / a) ≤ x) : K ≤ x ^ a := by
  apply (Real.rpow_inv_le_iff_of_pos hK hx ha).mp
  simpa only [one_div] using hroot

/-- Every period above the explicit threshold satisfies all six finite budgets. -/
theorem conditions_of_ge_threshold {c B C tau eps theta : ℝ}
    (hc : 0 < c) (hB : 0 < B) (hC : 0 ≤ C) (heps : 0 < eps)
    (heps1 : eps < 1) (htheta : 0 < theta) (hpower : 0 < 1 - tau * eps)
    (M : ℕ) {n : ℕ} (hn : threshold c B C tau eps theta M ≤ n) :
    2 ≤ n ∧ (M + 2 : ℕ) ≤ (n : ℝ) ^ eps ∧
      4 * C / B ≤ (n : ℝ) ^ (theta / 2) ∧
      4 * (n : ℝ) ^ eps < (n : ℝ) ∧
      1 ≤ 3 * c * (n : ℝ) ∧
      1 ≤ (B / 4) * (n : ℝ) ^ (1 - tau * eps) := by
  have hceil : ⌈realThreshold c B C tau eps theta M⌉₊ ≤ n := by
    unfold threshold at hn
    omega
  have hT : realThreshold c B C tau eps theta M ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  simp only [realThreshold, max_le_iff] at hT
  obtain ⟨h2, hMroot, hCBroot, h8root, hlin, hlastroot⟩ := hT
  have hn2 : 2 ≤ n := by exact_mod_cast h2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM := rpow_ge_of_ge_root hnpos.le (by positivity) heps hMroot
  have hCB : 4 * C / B ≤ (n : ℝ) ^ (theta / 2) := by
    apply rpow_ge_of_ge_root hnpos.le (by positivity) (by linarith)
    simpa only [one_div_div] using hCBroot
  have hEight := rpow_ge_of_ge_root hnpos.le (by norm_num : (0 : ℝ) ≤ 8)
    (by linarith : 0 < 1 - eps) h8root
  have hlast := rpow_ge_of_ge_root hnpos.le (by positivity) hpower hlastroot
  have hnpow : (0 : ℝ) < (n : ℝ) ^ eps := Real.rpow_pos_of_pos hnpos _
  have hmul : (n : ℝ) ^ eps * (n : ℝ) ^ (1 - eps) = n := by
    rw [← Real.rpow_add hnpos]
    simp only [add_sub_cancel, Real.rpow_one]
  have hlarge : 4 * (n : ℝ) ^ eps < n := by
    have hh := mul_le_mul_of_nonneg_left hEight hnpow.le
    nlinarith
  have hlinear : (1 : ℝ) ≤ 3 * c * n := by
    have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * c)).mp hlin
    nlinarith
  have hlast' : (1 : ℝ) ≤ (B / 4) * (n : ℝ) ^ (1 - tau * eps) := by
    have hh := (div_le_iff₀ hB).mp hlast
    nlinarith
  exact ⟨hn2, hM, hCB, hlarge, hlinear, hlast'⟩

/-- The explicit threshold specialized to the campaign's constants. -/
theorem period_conditions_of_ge_threshold {c tau eps : ℝ}
    (hc : 0 < c) (htau : 0 ≤ tau) (heps : 0 < eps)
    (htheta : 0 < 1 - (tau + 1) * eps) (M : ℕ) {n : ℕ}
    (hn : threshold c (c / (4 : ℝ) ^ tau)
      (4 + 4 / (1 - (tau + 1) * eps)) tau eps (1 - (tau + 1) * eps) M ≤ n) :
    let theta := 1 - (tau + 1) * eps
    let B := c / (4 : ℝ) ^ tau
    let C := 4 + 4 / theta
    2 ≤ n ∧ (M + 2 : ℕ) ≤ (n : ℝ) ^ eps ∧
      4 * C / B ≤ (n : ℝ) ^ (theta / 2) ∧
      4 * (n : ℝ) ^ eps < (n : ℝ) ∧
      1 ≤ 3 * c * (n : ℝ) ∧
      1 ≤ (B / 4) * (n : ℝ) ^ (1 - tau * eps) := by
  have heps1 : eps < 1 := by nlinarith [mul_nonneg htau heps.le]
  have hp : 0 < 1 - tau * eps := by nlinarith
  exact conditions_of_ge_threshold hc (by positivity) (by positivity) heps heps1 htheta hp M hn

#print axioms eventually_period_conditions
#print axioms conditions_of_ge_threshold
#print axioms period_conditions_of_ge_threshold

end CollatzConjecture.GrowingDiscrepancyThresholds
