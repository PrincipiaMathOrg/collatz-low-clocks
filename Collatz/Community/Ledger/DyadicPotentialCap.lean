import Mathlib
import Collatz.Community.Ledger.DyadicPotential

/-!
# Optimal dyadic pruning potential: step, cap, telescoping, optimality
(delegate lean-c325ddf29f73, note n-106904a7f2 sec. 1, items
(1), (3), (4), (5), (6); item (2) and the definitions are in the
landed `DyadicPotential.lean`, reusing `PsiPruning` constants
`kK = 1 / (2 log 3)`, `cC = kK * log (3/2)`.)

- (1) `dyadicF_step_le`: `f(3H/2) - f(H) ≤ c` for `H > 0`
  (same band if `H < (4/3) 2^n`, next band otherwise).
- (3) `dyadicFplus_step_le`, `dyadicFplus_sub_half_ge`: the `f₊`
  step inequalities; the halving one uses `f > 0` on `(1, 3]`
  together with `1/6 < c < 1/4`.
- (4) `dyadicF_le_cap`: `f(H) ≤ 3/4 - 2c` for `H > 0`, with
  equality at `H = 4` (`dyadicF_four`, landed). On each band
  `f = g_A(t) - n c` with `t = H / 2^n ∈ [1, 2)`,
  `A = 1 - 2^(-n)`, `g_A(t) = k log t + A / t`; `g_A` is
  antitone up to `t = A / k` and monotone after it (derivative
  sign `(k t - A) / t^2`), so `g_A(t) ≤ max (g_A 1) (g_A 2)`,
  and both endpoint values are dyadic values
  `1 - 2^(-m) - m c ≤ 3/4 - 2c`.
- (5) `dyadic_telescope_le`: in the pruning application form,
  for steps `H' (t+1) = H' t * 3^(b t) / 2`, `b t ∈ {0, 1}`,
  surviving (`H' (t+1) > 1`), the D-sum is `≤ c * r + (3/4 - 2c)`,
  by telescoping `f₊`.
- (6) `dyadic_cap_isLeast`: `3/4 - 2c` is the least constant
  for which (5) holds for all such step systems; two halvings
  from `H = 4 + ε` give `D = 3 / (4 + ε) → 3/4` at `r = 2`.
-/

namespace CollatzConjecture.DyadicPotential

open CollatzConjecture.PsiPruning

theorem cC_lt_quarter : cC < 1 / 4 := by
  have hlog : 2 * Real.log (3 / 2 : ℝ) < Real.log 3 := by
    have h1 : 2 * Real.log (3 / 2 : ℝ) = Real.log (9 / 4 : ℝ) := by
      rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [h1]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  unfold cC
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 3)]
  linarith [hlog]

theorem cC_gt_sixth : 1 / 6 < cC := by
  have hlog : Real.log 3 < 3 * Real.log (3 / 2 : ℝ) := by
    have h1 : 3 * Real.log (3 / 2 : ℝ) = Real.log (27 / 8 : ℝ) := by
      rw [show (27 / 8 : ℝ) = (3 / 2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [h1]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  unfold cC
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 3)]
  linarith [hlog]

theorem cap_pos : 0 < 3 / 4 - 2 * cC := by
  have h := cC_lt_quarter
  linarith

/-- Band characterization: `2^n ≤ H < 2^(n+1)` implies
`dyadicN H = n`. -/
theorem dyadicN_eq_of_band {H : ℝ} {n : ℕ}
    (h1 : (2 : ℝ) ^ n ≤ H) (h2 : H < (2 : ℝ) ^ (n + 1)) :
    dyadicN H = n := by
  have hH : 0 < H := lt_of_lt_of_le (by positivity) h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : (n : ℝ) ≤ Real.logb 2 H := by
    rw [Real.logb, le_div_iff₀ hlog2]
    have h3 : Real.log ((2 : ℝ) ^ n) ≤ Real.log H :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h3
    linarith [h3]
  have hlt : Real.logb 2 H < (n : ℝ) + 1 := by
    rw [Real.logb, div_lt_iff₀ hlog2]
    have h3 : Real.log H < Real.log ((2 : ℝ) ^ (n + 1)) :=
      Real.log_lt_log hH h2
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith [h3]
  unfold dyadicN
  rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hle)]
  exact ⟨hle, hlt⟩

/-- Item (1): `f(3H/2) - f(H) ≤ c` for all `H > 0`. -/
theorem dyadicF_step_le {H : ℝ} (hH : 0 < H) :
    dyadicF (3 * H / 2) - dyadicF H ≤ cC := by
  have hlogdiff : Real.log (3 * H / 2) - Real.log H = Real.log (3 / 2 : ℝ) := by
    have h1 : 3 * H / 2 = (3 / 2 : ℝ) * H := by ring
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hH)]
    ring
  have hc : cC = kK * Real.log (3 / 2 : ℝ) := c_eq_k_log32
  by_cases hsmall : H < 4 / 3
  · rw [dyadicF_eq_k_log_of_le_two (by linarith) (by linarith),
      dyadicF_eq_k_log_of_le_two hH (by linarith)]
    have h2 : kK * Real.log (3 * H / 2) - kK * Real.log H
        = kK * Real.log (3 / 2 : ℝ) := by
      rw [← mul_sub, hlogdiff]
    rw [h2, ← hc]
  · push_neg at hsmall
    have hH1 : 1 ≤ H := by linarith
    obtain ⟨hband1, hband2⟩ := dyadicN_band hH1
    set n := dyadicN H with hn
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    by_cases hcase : H < 4 / 3 * (2 : ℝ) ^ n
    · -- same band
      have hn' : dyadicN (3 * H / 2) = n := by
        apply dyadicN_eq_of_band
        · linarith [hband1]
        · rw [pow_succ]
          linarith [hcase]
      rw [dyadicF_eq_band (by linarith : (0 : ℝ) < 3 * H / 2),
        dyadicF_eq_band hH, hn', ← hn]
      have hfrac : ((2 : ℝ) ^ n - 1) / (3 * H / 2) - ((2 : ℝ) ^ n - 1) / H
          = -(((2 : ℝ) ^ n - 1) / (3 * H)) := by
        field_simp
        ring
      have hnonneg : 0 ≤ ((2 : ℝ) ^ n - 1) / (3 * H) :=
        div_nonneg (by linarith) (by linarith)
      have h2 : kK * Real.log (3 * H / 2) - kK * Real.log H
          = kK * Real.log (3 / 2 : ℝ) := by
        rw [← mul_sub, hlogdiff]
      linarith [hfrac, hnonneg, h2, hc]
    · -- next band
      push_neg at hcase
      have hn' : dyadicN (3 * H / 2) = n + 1 := by
        apply dyadicN_eq_of_band
        · rw [pow_succ]
          linarith [hcase]
        · have h3 : (2 : ℝ) ^ (n + 1 + 1) = 4 * (2 : ℝ) ^ n := by
            rw [pow_succ, pow_succ]
            ring
          rw [h3]
          have hband2' : H < 2 * (2 : ℝ) ^ n := by
            have h4 := hband2
            rw [pow_succ] at h4
            linarith [h4]
          linarith [hband2', hpow1]
      rw [dyadicF_eq_band (by linarith : (0 : ℝ) < 3 * H / 2),
        dyadicF_eq_band hH, hn', ← hn]
      have hfrac : ((2 : ℝ) ^ (n + 1) - 1) / (3 * H / 2)
            - ((2 : ℝ) ^ n - 1) / H
          = ((2 : ℝ) ^ n + 1) / (3 * H) := by
        rw [pow_succ]
        field_simp
        ring
      have hle : ((2 : ℝ) ^ n + 1) / (3 * H) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * H)]
        linarith [hcase, hpow1]
      have h2 : kK * Real.log (3 * H / 2) - kK * Real.log H
          = kK * Real.log (3 / 2 : ℝ) := by
        rw [← mul_sub, hlogdiff]
      have hcast : (((n + 1 : ℕ) : ℝ)) / 2 = (n : ℝ) / 2 + 1 / 2 := by
        push_cast
        ring
      linarith [hfrac, hle, h2, hc, hcast]

/-- `f > 0` on `(1, 3]` (used for the `f₊` halving inequality;
the note's `(1, 1/c]` range is not needed in full). -/
theorem dyadicF_pos_of_one_lt_le_three {H : ℝ} (h1 : 1 < H) (h3 : H ≤ 3) :
    0 < dyadicF H := by
  by_cases h2 : H ≤ 2
  · rw [dyadicF_eq_k_log_of_le_two (by linarith) h2]
    exact mul_pos kK_pos (Real.log_pos h1)
  · push_neg at h2
    have hn : dyadicN H = 1 := by
      apply dyadicN_eq_of_band
      · norm_num
        linarith
      · norm_num
        linarith
    have heq : dyadicF H = kK * Real.log H + 1 / H - 1 / 2 := by
      rw [dyadicF_eq_band (by linarith : (0 : ℝ) < H), hn]
      norm_num
    rw [heq]
    have hlog : kK * Real.log 2 < kK * Real.log H :=
      mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) h2) kK_pos
    have hinv : (1 : ℝ) / 3 ≤ 1 / H :=
      one_div_le_one_div_of_le (by linarith) h3
    have hc := c_add_k_log2
    have hc4 := cC_lt_quarter
    linarith [hlog, hinv, hc, hc4]

/-- Item (3), first part: `f₊(3H/2) - f₊(H) ≤ c`. -/
theorem dyadicFplus_step_le {H : ℝ} (hH : 0 < H) :
    dyadicFplus (3 * H / 2) - dyadicFplus H ≤ cC := by
  unfold dyadicFplus
  by_cases h : dyadicF (3 * H / 2) ≤ 0
  · rw [max_eq_right h]
    have h0 : (0 : ℝ) ≤ max (dyadicF H) 0 := le_max_right _ _
    have hc := cC_pos
    linarith
  · push_neg at h
    rw [max_eq_left h.le]
    have hle : dyadicF H ≤ max (dyadicF H) 0 := le_max_left _ _
    have hstep := dyadicF_step_le hH
    linarith

/-- Item (3), second part: `f₊(H) - f₊(H/2) ≥ 1/H - c` for `H > 2`. -/
theorem dyadicFplus_sub_half_ge {H : ℝ} (hH : 2 < H) :
    1 / H - cC ≤ dyadicFplus H - dyadicFplus (H / 2) := by
  have hhalf := dyadicF_sub_half hH
  unfold dyadicFplus
  by_cases h : 0 ≤ dyadicF (H / 2)
  · rw [max_eq_left h]
    have hle : dyadicF H ≤ max (dyadicF H) 0 := le_max_left _ _
    linarith [hhalf, hle]
  · push_neg at h
    rw [max_eq_right h.le]
    have h0 : (0 : ℝ) ≤ max (dyadicF H) 0 := le_max_right _ _
    suffices hle : 1 / H ≤ cC by linarith
    by_contra hcon
    push_neg at hcon
    have h6 : H < 6 := by
      have h1 : (1 : ℝ) / 6 < 1 / H := lt_trans cC_gt_sixth hcon
      have h2 := mul_lt_mul_of_pos_right h1 (by linarith : (0 : ℝ) < H)
      simp only [one_div] at h2
      rw [inv_mul_cancel₀ (by linarith : H ≠ 0)] at h2
      linarith [h2]
    have hpos := dyadicF_pos_of_one_lt_le_three
      (H := H / 2) (by linarith) (by linarith)
    linarith [hpos, h]

/-- Band profile `g_A(t) = k log t + A / t`. -/
noncomputable def bandG (A t : ℝ) : ℝ := kK * Real.log t + A * t⁻¹

theorem hasDerivAt_bandG {A x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (bandG A) (kK * x⁻¹ - A * (x ^ 2)⁻¹) x := by
  have h1 : HasDerivAt (fun y => kK * Real.log y) (kK * x⁻¹) x :=
    (Real.hasDerivAt_log hx).const_mul kK
  have h2 : HasDerivAt (fun y => A * y⁻¹) (A * (-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_inv hx).const_mul A
  have h3 := h1.add h2
  have heq : kK * x⁻¹ + A * (-(x ^ 2)⁻¹) = kK * x⁻¹ - A * (x ^ 2)⁻¹ := by ring
  rw [heq] at h3
  exact h3

/-- On `[1, 2]`, `g_A` is at most the larger endpoint value:
antitone while `k t ≤ A`, monotone after. -/
theorem bandG_le_max {A t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    bandG A t ≤ max (bandG A 1) (bandG A 2) := by
  have hdiff : ∀ s : Set ℝ, (∀ x ∈ s, x ≠ 0) →
      DifferentiableOn ℝ (bandG A) s := by
    intro s hs x hx
    exact (hasDerivAt_bandG (hs x hx)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x : ℝ, x ≠ 0 →
      deriv (bandG A) x = kK * x⁻¹ - A * (x ^ 2)⁻¹ :=
    fun x hx => (hasDerivAt_bandG hx).deriv
  have hsign : ∀ x : ℝ, x ≠ 0 →
      deriv (bandG A) x = (kK * x - A) / x ^ 2 := by
    intro x hx
    rw [hderiv x hx]
    field_simp
  by_cases ht : t ≤ A / kK
  · have hanti : AntitoneOn (bandG A) (Set.Icc 1 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 1 t)
      · exact (hdiff _ (fun x hx => by
          have := hx.1; positivity)).continuousOn
      · exact (hdiff _ (fun x hx => by
          have h1 : 1 ≤ x := hx.1
          positivity)).mono interior_subset
      · intro x hx
        have hxI := interior_subset hx
        have hx0 : x ≠ 0 := by
          have h1 : 1 ≤ x := hxI.1
          positivity
        rw [hsign x hx0]
        apply div_nonpos_of_nonpos_of_nonneg
        · have hxk : x * kK ≤ A := by
            have h1 : x ≤ A / kK := le_trans hxI.2 ht
            rwa [le_div_iff₀ kK_pos] at h1
          have h2 : kK * x = x * kK := by ring
          linarith [hxk, h2]
        · positivity
    have hle : bandG A t ≤ bandG A 1 :=
      hanti (Set.left_mem_Icc.mpr ht1) (Set.right_mem_Icc.mpr ht1) ht1
    exact le_max_of_le_left hle
  · push_neg at ht
    have hmono : MonotoneOn (bandG A) (Set.Icc t 2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t 2)
      · exact (hdiff _ (fun x hx => by
          have h1 : t ≤ x := hx.1
          have h2 : (0 : ℝ) < x := by linarith
          positivity)).continuousOn
      · exact (hdiff _ (fun x hx => by
          have h1 : t ≤ x := hx.1
          have h2 : (0 : ℝ) < x := by linarith
          positivity)).mono interior_subset
      · intro x hx
        have hxI := interior_subset hx
        have hx0 : x ≠ 0 := by
          have h1 : t ≤ x := hxI.1
          have h2 : (0 : ℝ) < x := by linarith
          positivity
        rw [hsign x hx0]
        apply div_nonneg _ (by positivity)
        have hxk : A ≤ x * kK := by
          have h1 : A / kK ≤ x := le_trans ht.le hxI.1
          rwa [div_le_iff₀ kK_pos] at h1
        have h2 : kK * x = x * kK := by ring
        linarith [hxk, h2]
    have hle : bandG A t ≤ bandG A 2 :=
      hmono (Set.left_mem_Icc.mpr ht2) (Set.right_mem_Icc.mpr ht2) ht2
    exact le_max_of_le_right hle

/-- Dyadic values `1 - 2^(-n) - n c ≤ 3/4 - 2c` for all `n`
(equality at `n = 2`; decreasing after, since the step
`2^(-(n+1)) - c ≤ 1/8 - 1/6 < 0`). -/
theorem dyadic_val_le_cap (n : ℕ) :
    1 - (2 : ℝ) ^ (-(n : ℤ)) - (n : ℝ) * cC ≤ 3 / 4 - 2 * cC := by
  have hstep : ∀ m : ℕ,
      1 - (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) - ((m + 2 : ℕ) : ℝ) * cC
        ≤ 3 / 4 - 2 * cC := by
    intro m
    induction m with
    | zero =>
      norm_num
    | succ m ih =>
      set a : ℝ := (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) with ha
      have ha_eq : a = ((2 : ℝ) ^ (m + 2))⁻¹ := by
        rw [ha, zpow_neg, zpow_natCast]
      have ha_pos : 0 < a := by rw [ha_eq]; positivity
      have ha_le : a ≤ 1 / 4 := by
        rw [ha_eq]
        have h1 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
          have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m + 2) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at h2 ⊢
          exact h2
        have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h1
        simpa [one_div] using h3
      have hnext : (2 : ℝ) ^ (-((m + 1 + 2 : ℕ) : ℤ)) = a / 2 := by
        rw [ha_eq, show m + 1 + 2 = (m + 2) + 1 by ring, zpow_neg,
          zpow_natCast, pow_succ]
        field_simp
      rw [hnext]
      have hc6 := cC_gt_sixth
      push_cast at ih ⊢
      linarith [ih, ha_le, hc6]
  match n with
  | 0 =>
    norm_num
    have h := cap_pos
    linarith
  | 1 =>
    norm_num
    have h := cC_lt_quarter
    linarith
  | m + 2 => exact hstep m

/-- Item (4): `f(H) ≤ 3/4 - 2c` for all `H > 0`
(equality at `H = 4` by the landed `dyadicF_four`). -/
theorem dyadicF_le_cap {H : ℝ} (hH : 0 < H) :
    dyadicF H ≤ 3 / 4 - 2 * cC := by
  by_cases hH1 : H < 1
  · rw [dyadicF_eq_k_log_of_le_two hH (by linarith)]
    have hlog : Real.log H < 0 := Real.log_neg hH hH1
    have h1 : kK * Real.log H < 0 := mul_neg_of_pos_of_neg kK_pos hlog
    have h2 := cap_pos
    linarith
  · push_neg at hH1
    obtain ⟨hband1, hband2⟩ := dyadicN_band hH1
    set n := dyadicN H with hn
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    set t : ℝ := H / (2 : ℝ) ^ n with ht
    have ht1 : 1 ≤ t := by
      rw [ht, le_div_iff₀ hpow_pos]
      simpa using hband1
    have ht2 : t < 2 := by
      rw [ht, div_lt_iff₀ hpow_pos, pow_succ] at *
      linarith [hband2]
    set A : ℝ := 1 - (2 : ℝ) ^ (-(n : ℤ)) with hA
    have hfeq : dyadicF H = bandG A t - (n : ℝ) * cC := by
      unfold dyadicF bandG
      rw [← hn, ← ht]
      have hfrac : A * t⁻¹ = ((2 : ℝ) ^ n - 1) / H := by
        rw [hA, ht, zpow_neg, zpow_natCast]
        field_simp
      rw [hfrac]
    have hle := bandG_le_max (A := A) (t := t) ht1 ht2.le
    rw [hfeq]
    rcases max_choice (bandG A 1) (bandG A 2) with hmax | hmax <;> rw [hmax] at hle
    · have hg1 : bandG A 1 = A := by
        unfold bandG
        simp
      rw [hg1, hA] at hle
      have hval := dyadic_val_le_cap n
      linarith [hle, hval]
    · have hg2 : bandG A 2 = kK * Real.log 2 + A / 2 := by
        unfold bandG
        norm_num
        ring
      rw [hg2, hA] at hle
      have hz : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) / 2 := by
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ]
        field_simp
      have hval := dyadic_val_le_cap (n + 1)
      rw [hz] at hval
      push_cast at hval
      have hc := c_add_k_log2
      linarith [hle, hval, hc]

theorem dyadicFplus_le_cap {H : ℝ} (hH : 0 < H) :
    dyadicFplus H ≤ 3 / 4 - 2 * cC := by
  unfold dyadicFplus
  exact max_le (dyadicF_le_cap hH) cap_pos.le

/-- Item (5): telescoping in the pruning application form.
For surviving steps `H' (t+1) = H' t * 3^(b t) / 2`,
`b t ∈ {0, 1}`, the D-sum over `r` steps is at most
`c * r + (3/4 - 2c)`. -/
theorem dyadic_telescope_le {H' : ℕ → ℝ} {b : ℕ → ℕ} {r : ℕ}
    (hpos : ∀ t < r, 0 < H' t)
    (hb : ∀ t < r, b t = 0 ∨ b t = 1)
    (hrel : ∀ t < r, H' (t + 1) = H' t * (3 : ℝ) ^ (b t) / 2)
    (hsurv : ∀ t < r, 1 < H' (t + 1)) :
    (∑ t ∈ Finset.range r, if b t = 0 then 1 / H' t else 0)
      ≤ cC * r + (3 / 4 - 2 * cC) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp
    have h := cap_pos
    linarith
  · have hstep : ∀ t ∈ Finset.range r,
        (if b t = 0 then 1 / H' t else 0)
          ≤ cC + (dyadicFplus (H' t) - dyadicFplus (H' (t + 1))) := by
      intro t ht
      have htr : t < r := Finset.mem_range.mp ht
      rcases hb t htr with hb0 | hb1
      · have hnext : H' (t + 1) = H' t / 2 := by
          rw [hrel t htr, hb0]
          simp
        have hH2 : 2 < H' t := by
          have h := hsurv t htr
          rw [hnext] at h
          linarith
        rw [if_pos hb0, hnext]
        have h := dyadicFplus_sub_half_ge hH2
        linarith [h]
      · have hnext : H' (t + 1) = 3 * H' t / 2 := by
          rw [hrel t htr, hb1]
          simp
          ring
        rw [if_neg (by omega : ¬ b t = 0), hnext]
        have h := dyadicFplus_step_le (hpos t htr)
        linarith [h]
    have htel : (∑ t ∈ Finset.range r,
          (dyadicFplus (H' t) - dyadicFplus (H' (t + 1))))
        = dyadicFplus (H' 0) - dyadicFplus (H' r) := by
      have h := Finset.sum_range_sub (fun t => dyadicFplus (H' t)) r
      have h2 : (∑ t ∈ Finset.range r,
            (dyadicFplus (H' t) - dyadicFplus (H' (t + 1))))
          = -(∑ t ∈ Finset.range r,
              (dyadicFplus (H' (t + 1)) - dyadicFplus (H' t))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun t _ => by ring)
      rw [h2, h]
      ring
    have hsum_le : (∑ t ∈ Finset.range r, if b t = 0 then 1 / H' t else 0)
        ≤ cC * r + (dyadicFplus (H' 0) - dyadicFplus (H' r)) := by
      calc (∑ t ∈ Finset.range r, if b t = 0 then 1 / H' t else 0)
          ≤ ∑ t ∈ Finset.range r,
              (cC + (dyadicFplus (H' t) - dyadicFplus (H' (t + 1)))) :=
            Finset.sum_le_sum hstep
        _ = cC * r + (dyadicFplus (H' 0) - dyadicFplus (H' r)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              htel, nsmul_eq_mul, mul_comm]
    have hf0 : dyadicFplus (H' 0) ≤ 3 / 4 - 2 * cC :=
      dyadicFplus_le_cap (hpos 0 hr)
    have hfr : 0 ≤ dyadicFplus (H' r) := le_max_right _ _
    linarith [hsum_le, hf0, hfr]

/-- Item (6): optimality. `3/4 - 2c` is the least constant
`cap` such that `D ≤ c * r + cap` for every abstract surviving
step system; any smaller cap fails at `r = 2` with two halvings
from `H = 4 + ε`, where `D = 3 / (4 + ε)`. -/
theorem dyadic_cap_isLeast :
    IsLeast {cap : ℝ | ∀ (r : ℕ) (H' : ℕ → ℝ) (b : ℕ → ℕ),
      (∀ t < r, 0 < H' t) → (∀ t < r, b t = 0 ∨ b t = 1) →
      (∀ t < r, H' (t + 1) = H' t * (3 : ℝ) ^ (b t) / 2) →
      (∀ t < r, 1 < H' (t + 1)) →
      (∑ t ∈ Finset.range r, if b t = 0 then 1 / H' t else 0)
        ≤ cC * r + cap} (3 / 4 - 2 * cC) := by
  constructor
  · intro r H' b hpos hb hrel hsurv
    exact dyadic_telescope_le hpos hb hrel hsurv
  · intro cap hcap
    by_contra hcon
    push_neg at hcon
    set δ : ℝ := 3 / 4 - 2 * cC - cap with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith [hcon]
    have h := hcap 2 (fun t => (4 + δ) / (2 : ℝ) ^ t) (fun _ => 0)
      (by intro t _
          positivity)
      (by intro t _
          exact Or.inl rfl)
      (by intro t _
          simp only [pow_zero, mul_one]
          rw [pow_succ]
          field_simp)
      (by intro t ht
          interval_cases t <;> norm_num <;> linarith [hδpos])
    have hsum : (∑ t ∈ Finset.range 2,
          if (fun _ => (0 : ℕ)) t = 0
            then 1 / ((fun t => (4 + δ) / (2 : ℝ) ^ t) t) else 0)
        = 3 / (4 + δ) := by
      simp [Finset.sum_range_succ]
      field_simp
      norm_num
    rw [hsum] at h
    have hgt : 3 / 4 - δ < 3 / (4 + δ) := by
      rw [lt_div_iff₀ (by linarith [hδpos] : (0 : ℝ) < 4 + δ)]
      nlinarith [hδpos, sq_pos_of_pos hδpos]
    have hcap_eq : cC * (2 : ℕ) + cap = 3 / 4 - δ := by
      rw [hδ]
      push_cast
      ring
    rw [hcap_eq] at h
    linarith [h, hgt]

#print axioms dyadicF_step_le
#print axioms dyadicFplus_step_le
#print axioms dyadicFplus_sub_half_ge
#print axioms dyadicF_le_cap
#print axioms dyadic_telescope_le
#print axioms dyadic_cap_isLeast

end CollatzConjecture.DyadicPotential
