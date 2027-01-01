import Mathlib

open Filter
open scoped Topology

namespace CollatzConjecture.NeverMergedNegligibility

/-- The exponent shape `H ↦ H ^ (1/3) * (log H) ^ (2/3)` from the P13 bound
in n-8050016fd1. There the logarithm is base 2; here natural log is used,
which only changes the positive constant `c`. -/
noncomputable def phi (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((1 / 3 : ℝ)) * (Real.log n) ^ ((2 / 3 : ℝ))

lemma phi_def (n : ℕ) :
    phi n = (n : ℝ) ^ ((1 / 3 : ℝ)) * (Real.log n) ^ ((2 / 3 : ℝ)) := rfl

/-- `log n ≤ t * n` eventually for every `t > 0`. -/
lemma log_le_mul_eventually {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ t * n := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  filter_upwards [eventually_gt_atTop ⌈(2 / t) ^ 2⌉₊, eventually_gt_atTop 0] with n hn hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsq : (2 / t) ^ 2 ≤ (n : ℝ) := by
    have h1 : (2 / t) ^ 2 ≤ (⌈(2 / t) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(2 / t) ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hn)
    exact le_trans h1 h2
  have hsqrt : 2 / t ≤ Real.sqrt n := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (div_nonneg (by norm_num) ht.le)] at h
  have h1 : (2 / t) * Real.sqrt n ≤ (n : ℝ) := by
    calc (2 / t) * Real.sqrt n ≤ Real.sqrt n * Real.sqrt n :=
          mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hlog : Real.log n ≤ 2 * Real.sqrt n := by
    have hsqrtpos : (0 : ℝ) < Real.sqrt n := by positivity
    have h2 := Real.log_le_sub_one_of_pos hsqrtpos
    have h3 : Real.log (Real.sqrt n) = Real.log n / 2 :=
      Real.log_sqrt (Nat.cast_nonneg n)
    rw [h3] at h2
    linarith
  have ht2 : t * (2 / t) = 2 := by field_simp
  have h4 : 2 * Real.sqrt n ≤ t * n := by
    calc 2 * Real.sqrt n = (t * (2 / t)) * Real.sqrt n := by rw [ht2]
      _ = t * ((2 / t) * Real.sqrt n) := by ring
      _ ≤ t * n := mul_le_mul_of_nonneg_left h1 ht.le
  exact le_trans hlog h4

/-- Eventually `1 ≤ log n`. -/
lemma one_le_log_eventually : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log n := by
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨i, hi⟩ := (tendsto_atTop_atTop.mp h) 1
  exact eventually_atTop.mpr ⟨i, hi⟩

/-- Eventually `n ^ (1/3) ≤ phi n`, since the log factor is at least `1`. -/
lemma phi_ge_eventually :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ((1 / 3 : ℝ)) ≤ phi n := by
  filter_upwards [one_le_log_eventually] with n hn
  have h1 : (1 : ℝ) ≤ (Real.log n) ^ ((2 / 3 : ℝ)) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hn
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    simpa using h
  calc (n : ℝ) ^ ((1 / 3 : ℝ)) = (n : ℝ) ^ ((1 / 3 : ℝ)) * 1 := (mul_one _).symm
    _ ≤ phi n :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- `phi n → ∞`. -/
lemma rpow_third_tendsto_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 3 : ℝ))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  by_cases hb : b ≤ 0
  · exact ⟨0, fun a _ => le_trans hb (Real.rpow_nonneg (Nat.cast_nonneg a) _)⟩
  · push_neg at hb
    refine ⟨⌈b ^ 3⌉₊, fun a ha => ?_⟩
    have haR : b ^ 3 ≤ (a : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast ha)
    have h1 : (b ^ 3 : ℝ) ^ ((1 / 3 : ℝ)) ≤ (a : ℝ) ^ ((1 / 3 : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hb.le 3) haR (by norm_num)
    have h2 : (b ^ 3 : ℝ) ^ ((1 / 3 : ℝ)) = b := by
      rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hb.le,
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    rwa [h2] at h1

lemma phi_tendsto_atTop : Tendsto phi atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨i, hi⟩ := (tendsto_atTop_atTop.mp rpow_third_tendsto_atTop) b
  obtain ⟨j, hj⟩ := eventually_atTop.mp phi_ge_eventually
  exact ⟨max i j, fun a ha => le_trans (hi a (le_trans (le_max_left i j) ha))
    (hj a (le_trans (le_max_right i j) ha))⟩

/-- `2 ^ (-(c/2) * phi n) → 0` for `c > 0`. -/
lemma two_rpow_neg_mul_phi_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (-((c / 2) * phi n))) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : (0 : ℝ) < (c / 2) * Real.log 2 := mul_pos (half_pos hc) hlog2
  have hEq : (fun n : ℕ => (2 : ℝ) ^ (-((c / 2) * phi n)))
      = fun n : ℕ => Real.exp (-(phi n * ((c / 2) * Real.log 2))) := by
    funext n
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hEq]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (phi_tendsto_atTop.atTop_mul_const hK))

/-- The polynomial factor `n ^ (3/2)` is eventually absorbed by half of the
exponential decay `2 ^ (-c * phi n)`. -/
lemma rate_le_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((3 / 2 : ℝ)) * (2 : ℝ) ^ (-(c * phi n))
        ≤ (2 : ℝ) ^ (-((c / 2) * phi n)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := ((Real.log 2 * c) / 3) ^ 3 with hAdef
  have hA : 0 < A := by
    rw [hAdef]
    exact pow_pos (div_pos (mul_pos hlog2 hc) (by norm_num)) 3
  have hAroot : A ^ ((1 / 3 : ℝ)) = (Real.log 2 * c) / 3 := by
    rw [hAdef, ← Real.rpow_natCast (((Real.log 2 * c) / 3)) 3,
      ← Real.rpow_mul (div_nonneg (mul_nonneg hlog2.le hc.le) (by norm_num)),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  filter_upwards [log_le_mul_eventually hA, one_le_log_eventually,
    eventually_gt_atTop 0] with n hnA hn1 hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlogpos : 0 < Real.log n := lt_of_lt_of_le one_pos hn1
  have hstep : (3 / 2) * (Real.log n) ^ ((1 / 3 : ℝ))
      ≤ (Real.log 2 * (c / 2)) * (n : ℝ) ^ ((1 / 3 : ℝ)) := by
    have h1 : (Real.log n) ^ ((1 / 3 : ℝ)) ≤ (A * (n : ℝ)) ^ ((1 / 3 : ℝ)) :=
      Real.rpow_le_rpow (le_trans one_pos.le hn1) hnA (by norm_num)
    have h2 : (A * (n : ℝ)) ^ ((1 / 3 : ℝ))
        = ((Real.log 2 * c) / 3) * (n : ℝ) ^ ((1 / 3 : ℝ)) := by
      rw [Real.mul_rpow hA.le (Nat.cast_nonneg n), hAroot]
    have h3 : (Real.log n) ^ ((1 / 3 : ℝ))
        ≤ ((Real.log 2 * c) / 3) * (n : ℝ) ^ ((1 / 3 : ℝ)) := by
      rwa [h2] at h1
    calc (3 / 2) * (Real.log n) ^ ((1 / 3 : ℝ))
        ≤ (3 / 2) * (((Real.log 2 * c) / 3) * (n : ℝ) ^ ((1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = (Real.log 2 * (c / 2)) * (n : ℝ) ^ ((1 / 3 : ℝ)) := by ring
  have hlogineq : (3 / 2) * Real.log n ≤ Real.log 2 * ((c / 2) * phi n) := by
    have hsplit : (Real.log n) ^ ((1 / 3 : ℝ)) * (Real.log n) ^ ((2 / 3 : ℝ))
        = Real.log n := by
      rw [← Real.rpow_add hlogpos,
        show (1 / 3 : ℝ) + (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    calc (3 / 2) * Real.log n
        = ((3 / 2) * (Real.log n) ^ ((1 / 3 : ℝ)))
            * (Real.log n) ^ ((2 / 3 : ℝ)) := by
          conv_lhs => rw [← hsplit]
          ring
      _ ≤ ((Real.log 2 * (c / 2)) * (n : ℝ) ^ ((1 / 3 : ℝ)))
            * (Real.log n) ^ ((2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hlogpos.le _)
      _ = Real.log 2 * ((c / 2) * phi n) := by rw [phi_def]; ring
  have hle : (n : ℝ) ^ ((3 / 2 : ℝ)) ≤ (2 : ℝ) ^ ((c / 2) * phi n) := by
    have e1 : (n : ℝ) ^ ((3 / 2 : ℝ)) = Real.exp ((3 / 2) * Real.log n) := by
      rw [Real.rpow_def_of_pos hnR]; congr 1; ring
    have e2 : (2 : ℝ) ^ ((c / 2) * phi n)
        = Real.exp (Real.log 2 * ((c / 2) * phi n)) :=
      Real.rpow_def_of_pos (by norm_num) _
    rw [e1, e2]
    exact Real.exp_le_exp.mpr hlogineq
  calc (n : ℝ) ^ ((3 / 2 : ℝ)) * (2 : ℝ) ^ (-(c * phi n))
      ≤ (2 : ℝ) ^ ((c / 2) * phi n) * (2 : ℝ) ^ (-(c * phi n)) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-((c / 2) * phi n)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

/-- The rate `n ^ (3/2) * 2 ^ (-c * phi n)` tends to `0`. -/
lemma rate_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((3 / 2 : ℝ)) * (2 : ℝ) ^ (-(c * phi n)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (two_rpow_neg_mul_phi_tendsto_zero hc) ?_ (rate_le_eventually hc)
  filter_upwards with n
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (Real.rpow_nonneg (by norm_num) _)

/-- Never-merged negligibility, conditional form of the theorem in
n-8050016fd1. The P13 bound and the `W_H` lower bound are explicit
hypotheses and are not claimed proved here; neither is the counting
inclusion step beyond `hle` (here `N n ≤ Nt n` for all `n`, with `N` the
strict never-merged count and `Nt` the P13 weak-survival count). -/
theorem never_merged_negligibility {N Nt W : ℕ → ℝ} {h c cp : ℝ}
    (hc : 0 < c) (hcp : 0 < cp)
    (hN0 : ∀ n, 0 ≤ N n)
    (hle : ∀ n, N n ≤ Nt n)
    (hP13 : ∀ᶠ n : ℕ in atTop, Nt n ≤ (2 : ℝ) ^ ((h * (n : ℝ)) - c * phi n))
    (hW : ∀ᶠ n : ℕ in atTop,
      cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ)) ≤ W n) :
    (∀ᶠ n : ℕ in atTop,
      N n / W n ≤ (1 / cp) * ((n : ℝ) ^ ((3 / 2 : ℝ)) * (2 : ℝ) ^ (-(c * phi n))))
    ∧ Tendsto (fun n : ℕ => N n / W n) atTop (𝓝 0) := by
  have hWpos_ev : ∀ᶠ n : ℕ in atTop, 0 < W n := by
    filter_upwards [hW, eventually_gt_atTop 0] with n hnW hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hpos : 0 < cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ)) :=
      div_pos (mul_pos hcp (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos hnR _)
    exact lt_of_lt_of_le hpos hnW
  have hrate : ∀ᶠ n : ℕ in atTop,
      N n / W n
        ≤ (1 / cp) * ((n : ℝ) ^ ((3 / 2 : ℝ)) * (2 : ℝ) ^ (-(c * phi n))) := by
    filter_upwards [hW, hP13, eventually_gt_atTop 0] with n hnW hnP hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hWlbpos : 0 < cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ)) :=
      div_pos (mul_pos hcp (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos hnR _)
    have hWpos : 0 < W n := lt_of_lt_of_le hWlbpos hnW
    have hNle : N n ≤ (2 : ℝ) ^ ((h * (n : ℝ)) - c * phi n) :=
      le_trans (hle n) hnP
    have hstep1 : N n / W n
        ≤ N n / (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ))) := by
      rw [div_le_iff₀ hWpos]
      have h1 : (1 : ℝ)
          ≤ W n / (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ))) :=
        (one_le_div hWlbpos).mpr hnW
      have h2 : N n * (1 : ℝ)
          ≤ N n * (W n / (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left h1 (hN0 n)
      have h3 : (N n / (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ)))) * W n
          = N n * (W n / (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ)))) := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
      rw [h3]
      simpa using h2
    have hstep2 : N n / (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ)))
        ≤ (2 : ℝ) ^ ((h * (n : ℝ)) - c * phi n)
          / (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ))) := by
      rw [div_le_iff₀ hWlbpos]
      have hbne : (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ))) ≠ 0 :=
        ne_of_gt hWlbpos
      have hcan : ((2 : ℝ) ^ ((h * (n : ℝ)) - c * phi n)
            / (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ))))
            * (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ)))
          = (2 : ℝ) ^ ((h * (n : ℝ)) - c * phi n) := by
        field_simp
      rw [hcan]
      exact hNle
    have hEq : (2 : ℝ) ^ ((h * (n : ℝ)) - c * phi n)
          / (cp * (2 : ℝ) ^ (h * (n : ℝ)) / (n : ℝ) ^ ((3 / 2 : ℝ)))
        = (1 / cp) * ((n : ℝ) ^ ((3 / 2 : ℝ)) * (2 : ℝ) ^ (-(c * phi n))) := by
      have e1 : ((n : ℝ) ^ ((3 / 2 : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hnR _).ne'
      have e2 : ((2 : ℝ) ^ (h * (n : ℝ))) ≠ 0 :=
        (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have e3 : ((2 : ℝ) ^ (c * phi n)) ≠ 0 :=
        (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have ecp : cp ≠ 0 := ne_of_gt hcp
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [hEq] at hstep2
    exact le_trans hstep1 hstep2
  refine ⟨hrate, ?_⟩
  have hlim : Tendsto
      (fun n : ℕ => (1 / cp) * ((n : ℝ) ^ ((3 / 2 : ℝ)) * (2 : ℝ) ^ (-(c * phi n))))
      atTop (𝓝 0) := by
    have hcm := (rate_tendsto_zero hc).const_mul (1 / cp)
    simpa using hcm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ hrate
  filter_upwards [hWpos_ev] with n hn
  exact div_nonneg (hN0 n) hn.le

end CollatzConjecture.NeverMergedNegligibility
