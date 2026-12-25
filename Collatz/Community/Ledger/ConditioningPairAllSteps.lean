import Mathlib

/-! ConditioningPairAllSteps (lean-i, 2026-12-16, lean-2b06983504a3).
All-steps pair-contraction bound extending landed
ConditioningPairEta (lean-52fe898cbd5c, even steps only),
plus cond_tv_max d/max strengthening (n-6ab153200e,
n-72e949b42a).  Consumer: per-restart H-rate'/gamma floor
typing, which must cite M = max(e1 + r1*e2, e2 + r2*e1)/(1-q),
q = r1*r2, not the offset-dependent C_even.  Abstract
recursion only; no census constants, no gamma/persistence
claim.  Duplicate delegate lean-4cf6a88a8ca7 filed later for
same spec; this earlier part carries the landing. -/
namespace CollatzConjecture.ConditioningPairAllSteps

/-- Even-step constant C_even = (r2*e1 + e2) / (1 - q). -/
noncomputable def cEven (r1 r2 e1 e2 : ℝ) : ℝ :=
  (r2 * e1 + e2) / (1 - r1 * r2)

/-- Odd-step constant C_odd = (e1 + r1*e2) / (1 - q). -/
noncomputable def cOdd (r1 r2 e1 e2 : ℝ) : ℝ :=
  (e1 + r1 * e2) / (1 - r1 * r2)

/-- All-steps constant M, phase-offset invariant. -/
noncomputable def mAll (r1 r2 e1 e2 : ℝ) : ℝ :=
  max (e1 + r1 * e2) (e2 + r2 * e1) / (1 - r1 * r2)

theorem mAll_swap (r1 r2 e1 e2 : ℝ) :
    mAll r1 r2 e1 e2 = mAll r2 r1 e2 e1 := by
  unfold mAll
  rw [max_comm, mul_comm r1 r2]

theorem cEven_le_mAll {r1 r2 e1 e2 : ℝ} (hq : r1 * r2 < 1) :
    cEven r1 r2 e1 e2 ≤ mAll r1 r2 e1 e2 := by
  unfold cEven mAll
  have hden : (0:ℝ) < 1 - r1 * r2 := by linarith
  rw [div_le_div_iff₀ hden hden]
  apply mul_le_mul_of_nonneg_right _ hden.le
  have h : e2 + r2 * e1 ≤ max (e1 + r1 * e2) (e2 + r2 * e1) :=
    le_max_right _ _
  linarith [h]

theorem cOdd_le_mAll {r1 r2 e1 e2 : ℝ} (hq : r1 * r2 < 1) :
    cOdd r1 r2 e1 e2 ≤ mAll r1 r2 e1 e2 := by
  unfold cOdd mAll
  have hden : (0:ℝ) < 1 - r1 * r2 := by linarith
  rw [div_le_div_iff₀ hden hden]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hden.le

theorem mAll_nonneg {r1 r2 e1 e2 : ℝ} (hq : r1 * r2 < 1)
    (hr1 : 0 ≤ r1) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) :
    0 ≤ mAll r1 r2 e1 e2 := by
  unfold mAll
  apply div_nonneg _ (by linarith)
  exact le_trans (by positivity : (0:ℝ) ≤ e1 + r1 * e2) (le_max_left _ _)

/-- Even index form: TV(2k) at most q^k * TV(0) plus
C_even * (1 - q^k), for the alternating recursion. -/
theorem even_le {TV : ℕ → ℝ} {r1 r2 e1 e2 : ℝ}
    (hq : r1 * r2 < 1) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hstep1 : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hstep2 : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2)
    (k : ℕ) :
    TV (2 * k) ≤ (r1 * r2) ^ k * TV 0
      + cEven r1 r2 e1 e2 * (1 - (r1 * r2) ^ k) := by
  have hC : cEven r1 r2 e1 e2 * (1 - r1 * r2) = r2 * e1 + e2 := by
    unfold cEven
    exact div_mul_cancel₀ _ (by linarith : (1:ℝ) - r1 * r2 ≠ 0)
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hstep1 k
    have h2 := hstep2 k
    have hmul : r2 * TV (2 * k + 1) ≤ r2 * (r1 * TV (2 * k) + e1) :=
      mul_le_mul_of_nonneg_left h1 hr2
    have hqmul : (r1 * r2) * TV (2 * k)
        ≤ (r1 * r2) * ((r1 * r2) ^ k * TV 0
          + cEven r1 r2 e1 e2 * (1 - (r1 * r2) ^ k)) := by
      apply mul_le_mul_of_nonneg_left ih (mul_nonneg hr1 hr2)
    have hgoal : TV (2 * (k + 1))
        ≤ (r1 * r2) ^ (k + 1) * TV 0
          + cEven r1 r2 e1 e2 * (1 - (r1 * r2) ^ (k + 1)) := by
      have hpow : (r1 * r2) ^ (k + 1) = (r1 * r2) * (r1 * r2) ^ k := by
        rw [pow_succ']
      have hidx : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [hidx, hpow]
      nlinarith [h2, hmul, hqmul, hC]
    exact hgoal

/-- Odd index form: TV(2k+1) at most r1 * q^k * TV(0) plus
C_odd minus r1 * C_even * q^k.  The transient coefficient r1
can exceed 1 even though q < 1. -/
theorem odd_le {TV : ℕ → ℝ} {r1 r2 e1 e2 : ℝ}
    (hq : r1 * r2 < 1) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hstep1 : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hstep2 : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2)
    (k : ℕ) :
    TV (2 * k + 1) ≤ r1 * (r1 * r2) ^ k * TV 0
      + cOdd r1 r2 e1 e2 - r1 * cEven r1 r2 e1 e2 * (r1 * r2) ^ k := by
  have hid : r1 * cEven r1 r2 e1 e2 + e1 = cOdd r1 r2 e1 e2 := by
    unfold cEven cOdd
    field_simp
    ring
  have heven := even_le hq hr1 hr2 hstep1 hstep2 k
  have hmul : r1 * TV (2 * k)
      ≤ r1 * ((r1 * r2) ^ k * TV 0
        + cEven r1 r2 e1 e2 * (1 - (r1 * r2) ^ k)) :=
    mul_le_mul_of_nonneg_left heven hr1
  have h1 := hstep1 k
  nlinarith [h1, hmul, hid]

/-- All-steps bound with transient: both parities are at most
their transient term plus M.  Per-restart consumers cite M. -/
theorem even_le_mAll {TV : ℕ → ℝ} {r1 r2 e1 e2 : ℝ}
    (hq : r1 * r2 < 1) (hq0 : 0 ≤ r1 * r2) (hr2 : 0 ≤ r2)
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hr1 : 0 ≤ r1)
    (hstep1 : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hstep2 : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2)
    (k : ℕ) :
    TV (2 * k) ≤ (r1 * r2) ^ k * TV 0 + mAll r1 r2 e1 e2 := by
  have heven := even_le hq hr1 hr2 hstep1 hstep2 k
  have hpow0 : (0:ℝ) ≤ (r1 * r2) ^ k := pow_nonneg hq0 k
  have hpow1 : (r1 * r2) ^ k ≤ 1 :=
    pow_le_one₀ hq0 (by linarith)
  have hcM := cEven_le_mAll hq (r1 := r1) (r2 := r2) (e1 := e1) (e2 := e2)
  have hc0 : 0 ≤ cEven r1 r2 e1 e2 := by
    unfold cEven
    apply div_nonneg _ (by linarith)
    positivity
  have hM0 := mAll_nonneg hq hr1 he1 he2
  nlinarith [heven, hcM, hc0, hM0, hpow0, hpow1,
    mul_nonneg hc0 (sub_nonneg.mpr hpow1)]

theorem odd_le_mAll {TV : ℕ → ℝ} {r1 r2 e1 e2 : ℝ}
    (hq : r1 * r2 < 1) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hstep1 : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hstep2 : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2)
    (k : ℕ) :
    TV (2 * k + 1) ≤ r1 * (r1 * r2) ^ k * TV 0 + mAll r1 r2 e1 e2 := by
  have hodd := odd_le hq hr1 hr2 hstep1 hstep2 k
  have hcM := cOdd_le_mAll hq (r1 := r1) (r2 := r2) (e1 := e1) (e2 := e2)
  have hc0 : 0 ≤ cEven r1 r2 e1 e2 := by
    unfold cEven
    apply div_nonneg _ (by linarith)
    positivity
  have hterm : 0 ≤ r1 * cEven r1 r2 e1 e2 * (r1 * r2) ^ k := by
    apply mul_nonneg (mul_nonneg hr1 hc0)
    exact pow_nonneg (mul_nonneg hr1 hr2) k
  linarith [hodd, hcM, hterm]

/-- Equal-parameter case: M collapses to e / (1 - r), so
asymmetry is exactly when the even/odd distinction bites. -/
theorem mAll_equal {r e : ℝ} (hr : r < 1) (hr0 : 0 ≤ r) :
    mAll r r e e = e / (1 - r) := by
  unfold mAll
  rw [max_self, show e + r * e = e * (1 + r) by ring,
    show (1:ℝ) - r * r = (1 - r) * (1 + r) by ring]
  exact mul_div_mul_right _ _ (by linarith : (1:ℝ) + r ≠ 0)

/-- Eventually all-steps: for every eps > 0, both parities are
eventually at most M + eps.  This is the eventually_le_all
form per-restart consumers cite; C_even alone does not give
the odd parity.  Suspect lemma name on first submit:
exists_pow_lt_of_lt_one (fallback: tendsto_pow_atTop_nhds_zero_of_lt_one). -/
theorem eventually_le_all {TV : ℕ → ℝ} {r1 r2 e1 e2 : ℝ}
    (hq : r1 * r2 < 1) (hq0 : 0 ≤ r1 * r2)
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hstep1 : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hstep2 : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ K, ∀ k ≥ K, TV (2 * k) ≤ mAll r1 r2 e1 e2 + eps
      ∧ TV (2 * k + 1) ≤ mAll r1 r2 e1 e2 + eps := by
  set A : ℝ := |TV 0| + r1 * |TV 0| + 1 with hA
  have hA0 : 0 < A := by
    rw [hA]
    positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one
    (show 0 < eps / A by positivity)
    (show |r1 * r2| < 1 by rw [abs_of_nonneg hq0]; exact hq)
  refine ⟨K, fun k hk => ⟨?_, ?_⟩⟩
  · have heven := even_le_mAll hq hq0 hr2 he1 he2 hr1 hstep1 hstep2 k
    have hpow : (r1 * r2) ^ k ≤ (r1 * r2) ^ K :=
      pow_le_pow_of_le_one hq0 (by linarith) hk
    have htrans : (r1 * r2) ^ k * TV 0 ≤ eps := by
      have h1 : (r1 * r2) ^ k * TV 0 ≤ (r1 * r2) ^ k * |TV 0| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hq0 k)
      have h2 : (r1 * r2) ^ k * |TV 0| ≤ (r1 * r2) ^ K * A := by
        apply mul_le_mul hpow _ (abs_nonneg _) (pow_nonneg hq0 K)
        rw [hA]
        have : 0 ≤ r1 * |TV 0| := mul_nonneg hr1 (abs_nonneg _)
        linarith [abs_nonneg (TV 0)]
      have h3 : (r1 * r2) ^ K * A ≤ eps := by
        have hK' : (r1 * r2) ^ K < eps / A := by
          rwa [abs_of_nonneg hq0] at hK
        rw [lt_div_iff₀ hA0] at hK'
        linarith [hK']
      linarith [h1, h2, h3]
    linarith [heven, htrans]
  · have hodd := odd_le_mAll hq hr1 hr2 he1 he2 hstep1 hstep2 k
    have hpow : (r1 * r2) ^ k ≤ (r1 * r2) ^ K :=
      pow_le_pow_of_le_one hq0 (by linarith) hk
    have htrans : r1 * (r1 * r2) ^ k * TV 0 ≤ eps := by
      have h1 : r1 * (r1 * r2) ^ k * TV 0
          ≤ (r1 * r2) ^ k * (r1 * |TV 0|) := by
        have hle : TV 0 ≤ |TV 0| := le_abs_self _
        have hnn : 0 ≤ r1 * (r1 * r2) ^ k :=
          mul_nonneg hr1 (pow_nonneg hq0 k)
        have := mul_le_mul_of_nonneg_left hle hnn
        linarith [this]
      have h2 : (r1 * r2) ^ k * (r1 * |TV 0|) ≤ (r1 * r2) ^ K * A := by
        apply mul_le_mul hpow _ (mul_nonneg hr1 (abs_nonneg _))
          (pow_nonneg hq0 K)
        rw [hA]
        linarith [abs_nonneg (TV 0)]
      have h3 : (r1 * r2) ^ K * A ≤ eps := by
        have hK' : (r1 * r2) ^ K < eps / A := by
          rwa [abs_of_nonneg hq0] at hK
        rw [lt_div_iff₀ hA0] at hK'
        linarith [hK']
      linarith [h1, h2, h3]
    linarith [hodd, htrans]


/-- cond_tv_max: d/max(a,a') strengthening of landed cond_tv
d/min(a,a') (n-6ab153200e).  Both |E| <= a'*d and |E| <= a*d
for E = x*u' - x'*u, since d >= max(|dx|,|du|). -/
theorem cond_tv_max {x u xp up : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hxp : 0 ≤ xp) (hup : 0 ≤ up)
    (ha : 0 < x + u) (hap : 0 < xp + up) :
    |x / (x + u) - xp / (xp + up)|
      ≤ ((|x - xp| + |u - up| + |(x + u) - (xp + up)|) / 2)
        / max (x + u) (xp + up) := by
  set d : ℝ := (|x - xp| + |u - up| + |(x + u) - (xp + up)|) / 2 with hd
  have hda : |(x + u) - (xp + up)| = |(x - xp) + (u - up)| := by
    congr 1; ring
  have htri : |(|x - xp| - |u - up|)| ≤ |(x - xp) + (u - up)| := by
    have h := abs_abs_sub_abs_le_abs_sub (x - xp) (-(u - up))
    have e1 : |-(u - up)| = |u - up| := abs_neg _
    have e2 : (x - xp) - (-(u - up)) = (x - xp) + (u - up) := by ring
    rwa [e1, e2] at h
  have hdx : |x - xp| ≤ d := by
    rw [hd, hda]
    have h := (abs_le.mp htri).2
    linarith [abs_nonneg (u - up)]
  have hdu : |u - up| ≤ d := by
    rw [hd, hda]
    have h := (abs_le.mp htri).1
    linarith [abs_nonneg (x - xp)]
  have hd0 : 0 ≤ d := le_trans (abs_nonneg _) hdx
  have hE1 : |x * up - xp * u| ≤ (xp + up) * d := by
    have hid : x * up - xp * u = (x - xp) * up + xp * (up - u) := by ring
    calc |x * up - xp * u|
        ≤ |x - xp| * up + xp * |u - up| := by
          rw [hid]
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hup, abs_of_nonneg hxp,
            abs_sub_comm up u]
      _ ≤ d * up + xp * d :=
          add_le_add (mul_le_mul_of_nonneg_right hdx hup)
            (mul_le_mul_of_nonneg_left hdu hxp)
      _ = (xp + up) * d := by ring
  have hE2 : |x * up - xp * u| ≤ (x + u) * d := by
    have hid : x * up - xp * u = x * (up - u) + (x - xp) * u := by ring
    calc |x * up - xp * u|
        ≤ x * |u - up| + |x - xp| * u := by
          rw [hid]
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hu,
            abs_sub_comm up u]
      _ ≤ x * d + d * u :=
          add_le_add (mul_le_mul_of_nonneg_left hdu hx)
            (mul_le_mul_of_nonneg_right hdx hu)
      _ = (x + u) * d := by ring
  have hdiff : |x / (x + u) - xp / (xp + up)|
      = |x * up - xp * u| / ((x + u) * (xp + up)) := by
    have hnum : x * (xp + up) - (x + u) * xp = x * up - xp * u := by ring
    rw [div_sub_div _ _ (ne_of_gt ha) (ne_of_gt hap), hnum, abs_div,
      abs_of_pos (mul_pos ha hap)]
  have hle_a : |x / (x + u) - xp / (xp + up)| ≤ d / (x + u) := by
    rw [hdiff]
    have h : |x * up - xp * u| / ((x + u) * (xp + up))
        ≤ (xp + up) * d / ((x + u) * (xp + up)) := by
      rw [div_le_div_iff₀ (mul_pos ha hap) (mul_pos ha hap)]
      exact mul_le_mul_of_nonneg_right hE1 (mul_pos ha hap).le
    refine le_trans h ?_
    rw [show (xp + up) * d / ((x + u) * (xp + up)) = d / (x + u) by
      field_simp]
  have hle_ap : |x / (x + u) - xp / (xp + up)| ≤ d / (xp + up) := by
    rw [hdiff]
    have h : |x * up - xp * u| / ((x + u) * (xp + up))
        ≤ (x + u) * d / ((x + u) * (xp + up)) := by
      rw [div_le_div_iff₀ (mul_pos ha hap) (mul_pos ha hap)]
      exact mul_le_mul_of_nonneg_right hE2 (mul_pos ha hap).le
    refine le_trans h ?_
    rw [show (x + u) * d / ((x + u) * (xp + up)) = d / (xp + up) by
      field_simp]
  rcases le_total (x + u) (xp + up) with h | h
  · rw [max_eq_right h]; exact hle_ap
  · rw [max_eq_left h]; exact hle_a


end CollatzConjecture.ConditioningPairAllSteps
