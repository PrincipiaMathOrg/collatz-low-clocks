import Mathlib
import Collatz.Community.Ledger.ForwardFreeHalving

/-! # Valuation Fee Boundary and Exact Escape Chains

This module establishes the sharp boundary separating obstructed finite/power-scaled
rank weights from genuine valuation-dependent escape witnesses:

1. **Polynomial rank leading-term & tie reduction** (`power_rank_leading_and_tie`):
   For any rational exponent `p / q > 0` (`0 < p`, `0 < q`), eventual descent of
   `w₂^q * (a₂ + λ₂ * x)^p < w₁^q * (a₁ + λ₁ * x)^p` implies `w₂^q * λ₂^p ≤ w₁^q * λ₁^p`,
   with ties resolved strictly by `a₂ / λ₂ < a₁ / λ₁`.
2. **Crossing-helper lower bound & obstruction** (`crossing_power_lower_bound`,
   `no_finite_power_fee_cover`): Every crossing helper (`a_t ≤ 0`, `1 ≤ a_t + 7 * λ_t`)
   satisfies `1 / 7 ≤ λ_t` and `-7 < a_t / λ_t ≤ 0`; any finite `(fee, helper)` class
   therefore admits no infinite descending power-scaled rank chain.
3. **2-adic escape chain** (`two_adic_escape_step`, `two_adic_escape_anchor`,
   `two_adic_escape_weight_vanishes`): For `c_t(X) = 3 * 2^(6*t) * X - 2^(6*t+1)`,
   `shortcutStep^[6] (c_{t+1}(X)) = c_t(X)` for all `X ≥ 1`, and
   `shortcutStep^[6*t+1] (c_t(X)) = shortcutStep^[5] (16 * X - 12)` whenever `2^(6*t+1) ∣ X`,
   while `(1/3)^v_2 * λ_t = (64/729)^t → 0`.
4. **Stopping-time escape chain** (`stop_time_escape_step`): For
   `c_t(X) = 4 * 2^(6*(N - t)) * 3^(6*t + 1) * X - 512`, whenever `t < N` and `128 ∣ X`,
   `shortcutStep^[15] (c_t(X)) = shortcutStep^[9] (c_{t+1}(X))`, dropping stopping time
   by `6` per step while multiplying slope by `729 / 64`.
-/

namespace CollatzConjecture.ValuationFeeBoundary

open Function OneFamilyChainEndToEnd

/-- `CrossingHelper a lam` records the rational base-cut invariants at `(X₂, X₃) = (0, 7)`. -/
structure CrossingHelper (a lam : ℚ) : Prop where
  lam_pos : 0 < lam
  a_nonpos : a ≤ 0
  at_seven_ge_one : 1 ≤ a + 7 * lam

theorem crossing_lam_ge_one_seventh {a lam : ℚ} (h : CrossingHelper a lam) :
    (1 / 7 : ℚ) ≤ lam := by
  linarith [h.a_nonpos, h.at_seven_ge_one]

theorem crossing_ratio_bounds {a lam : ℚ} (h : CrossingHelper a lam) :
    (-7 : ℚ) < a / lam ∧ a / lam ≤ 0 := by
  have hl := h.lam_pos
  have ha1 : (-7 : ℚ) * lam < a := by linarith [h.at_seven_ge_one]
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg h.a_nonpos hl.le⟩
  rw [lt_div_iff₀ hl]
  exact ha1

theorem crossing_power_lower_bound {w a lam : ℚ} {wmin : ℚ} {p q : ℕ}
    (_hp : 0 < p) (_hq : 0 < q) (hwmin : 0 < wmin) (hw : wmin ≤ w)
    (hc : CrossingHelper a lam) :
    wmin ^ q * (1 / 7 : ℚ) ^ p ≤ w ^ q * lam ^ p := by
  have h1 : wmin ^ q ≤ w ^ q := pow_le_pow_left₀ hwmin.le hw q
  have h2 : (1 / 7 : ℚ) ^ p ≤ lam ^ p :=
    pow_le_pow_left₀ (by norm_num) (crossing_lam_ge_one_seventh hc) p
  exact mul_le_mul h1 h2 (pow_nonneg (by norm_num) p) (pow_nonneg (by linarith) q)

private theorem power_ratio_lt_of_eventual {a₁ lam₁ w₁ a₂ lam₂ w₂ : ℚ} {p q : ℕ}
    (hp : 0 < p) (_hq : 0 < q) (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (h : ∃ X : ℚ, ∀ x ≥ X, w₂ ^ q * (a₂ + lam₂ * x) ^ p < w₁ ^ q * (a₁ + lam₁ * x) ^ p) :
    w₂ ^ q * lam₂ ^ p ≤ w₁ ^ q * lam₁ ^ p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨X, hX⟩ := h
  set M₁ := w₁ ^ q * lam₁ ^ p
  set M₂ := w₂ ^ q * lam₂ ^ p
  have hM1 : 0 < M₁ := mul_pos (pow_pos hw₁ q) (pow_pos hl₁ p)
  have hM2 : 0 < M₂ := mul_pos (pow_pos hw₂ q) (pow_pos hl₂ p)
  -- Wait: for huge x, if M₁ < M₂, pick x so that M₂*(1-t)^p > M₁*(1+t)^p.
  set c := |a₁| / lam₁ + |a₂| / lam₂ + 1
  have hc : 0 < c := by positivity
  set t := min (1 / (4 * (p : ℚ))) ((M₂ - M₁) / (4 * (p : ℚ) * M₂))
  have ht_pos : 0 < t := by
    apply lt_min
    · positivity
    · exact div_pos (sub_pos.mpr hlt) (by positivity)
  have ht_le1 : t ≤ 1 / (4 * (p : ℚ)) := min_le_left _ _
  have ht_le2 : t ≤ (M₂ - M₁) / (4 * (p : ℚ) * M₂) := min_le_right _ _
  have hpt_le : (p : ℚ) * t ≤ 1 / 4 := by
    calc (p : ℚ) * t ≤ (p : ℚ) * (1 / (4 * (p : ℚ))) :=
          mul_le_mul_of_nonneg_left ht_le1 (by positivity)
      _ = 1 / 4 := by field_simp
  have hpt_lt1 : (p : ℚ) * t < 1 := by linarith
  have ht_lt1 : t < 1 := by
    have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    nlinarith
  have hbern : 1 - (p : ℚ) * t ≤ (1 - t) ^ p := by
    have hge : (-2 : ℚ) ≤ -t := by linarith
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hge p
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  have h1pt_le_inv : 1 + t ≤ (1 - t)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1mt_pos]
    nlinarith [sq_nonneg t]
  have hpow_upper : (1 + t) ^ p ≤ ((1 - t) ^ p)⁻¹ := by
    calc (1 + t) ^ p ≤ ((1 - t)⁻¹) ^ p := pow_le_pow_left₀ (by linarith) h1pt_le_inv p
      _ = ((1 - t) ^ p)⁻¹ := by rw [inv_pow]
  set x := max X (c / t + 1)
  have hxX : X ≤ x := le_max_left _ _
  have hxc : c / t < x := by
    have : c / t < c / t + 1 := by linarith
    exact lt_of_lt_of_le this (le_max_right _ _)
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hc ht_pos) (le_of_lt hxc)
  have hcx : c / x < t := (div_lt_iff₀ hx_pos).mpr (by
    calc c = t * (c / t) := by field_simp
      _ < t * x := mul_lt_mul_of_pos_left hxc ht_pos)
  have hbound1 : a₁ + lam₁ * x ≤ lam₁ * x * (1 + t) := by
    have h1 : |a₁| / lam₁ < c := by
      have : 0 ≤ |a₂| / lam₂ := by positivity
      linarith
    have h2 : a₁ ≤ |a₁| := le_abs_self a₁
    have h3 : |a₁| < lam₁ * x * t := by
      calc |a₁| = lam₁ * (|a₁| / lam₁) := by field_simp
        _ < lam₁ * c := mul_lt_mul_of_pos_left h1 hl₁
        _ < lam₁ * (t * x) :=
            mul_lt_mul_of_pos_left ((div_lt_iff₀ hx_pos).mp hcx) hl₁
        _ = lam₁ * x * t := by ring
    linarith
  have hbound2 : lam₂ * x * (1 - t) ≤ a₂ + lam₂ * x := by
    have h1 : |a₂| / lam₂ < c := by
      have : 0 ≤ |a₁| / lam₁ := by positivity
      linarith
    have h2 : -|a₂| ≤ a₂ := neg_abs_le a₂
    have h3 : |a₂| < lam₂ * x * t := by
      calc |a₂| = lam₂ * (|a₂| / lam₂) := by field_simp
        _ < lam₂ * c := mul_lt_mul_of_pos_left h1 hl₂
        _ < lam₂ * (t * x) :=
            mul_lt_mul_of_pos_left ((div_lt_iff₀ hx_pos).mp hcx) hl₂
        _ = lam₂ * x * t := by ring
    linarith
  have hnonneg2 : 0 ≤ lam₂ * x * (1 - t) := by positivity
  have hnonneg1 : 0 ≤ a₁ + lam₁ * x := by
    have h1 : -|a₁| ≤ a₁ := neg_abs_le a₁
    have h2 : |a₁| / lam₁ < c := by
      have : 0 ≤ |a₂| / lam₂ := by positivity
      linarith
    have h3 : |a₁| < lam₁ * x := by
      have ht1 : t * x ≤ x := mul_le_of_le_one_left hx_pos.le ht_lt1.le
      calc |a₁| = lam₁ * (|a₁| / lam₁) := by field_simp
        _ < lam₁ * c := mul_lt_mul_of_pos_left h2 hl₁
        _ < lam₁ * (t * x) :=
            mul_lt_mul_of_pos_left ((div_lt_iff₀ hx_pos).mp hcx) hl₁
        _ ≤ lam₁ * x := mul_le_mul_of_nonneg_left ht1 hl₁.le
    linarith
  have hrhs : w₁ ^ q * (a₁ + lam₁ * x) ^ p ≤ M₁ * x ^ p * ((1 - t) ^ p)⁻¹ := by
    calc w₁ ^ q * (a₁ + lam₁ * x) ^ p
        ≤ w₁ ^ q * (lam₁ * x * (1 + t)) ^ p :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg1 hbound1 p) (pow_nonneg hw₁.le q)
      _ = w₁ ^ q * ((lam₁ * x) ^ p * (1 + t) ^ p) := by rw [mul_pow]
      _ = w₁ ^ q * (lam₁ ^ p * x ^ p * (1 + t) ^ p) := by rw [mul_pow]
      _ = M₁ * x ^ p * (1 + t) ^ p := by dsimp [M₁]; ring
      _ ≤ M₁ * x ^ p * ((1 - t) ^ p)⁻¹ :=
            mul_le_mul_of_nonneg_left hpow_upper (by positivity)
  have hlhs : M₂ * x ^ p * (1 - t) ^ p ≤ w₂ ^ q * (a₂ + lam₂ * x) ^ p := by
    calc M₂ * x ^ p * (1 - t) ^ p
        = w₂ ^ q * (lam₂ ^ p * x ^ p * (1 - t) ^ p) := by dsimp [M₂]; ring
      _ = w₂ ^ q * ((lam₂ * x) ^ p * (1 - t) ^ p) := by rw [mul_pow]
      _ = w₂ ^ q * (lam₂ * x * (1 - t)) ^ p := by rw [← mul_pow]
      _ ≤ w₂ ^ q * (a₂ + lam₂ * x) ^ p :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg2 hbound2 p) (pow_nonneg hw₂.le q)
  have h1mt_pow_pos : 0 < (1 - t) ^ p := pow_pos h1mt_pos p
  have hmain : M₁ * ((1 - t) ^ p)⁻¹ < M₂ * (1 - t) ^ p := by
    rw [← div_eq_mul_inv, div_lt_iff₀ h1mt_pow_pos]
    have hsq : (1 - (p : ℚ) * t) ^ 2 ≤ ((1 - t) ^ p) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hbern 2
    have hstep : M₁ < M₂ * (1 - (p : ℚ) * t) ^ 2 := by
      have h4 : 4 * (p : ℚ) * M₂ * t ≤ M₂ - M₁ := by
        calc 4 * (p : ℚ) * M₂ * t
            ≤ 4 * (p : ℚ) * M₂ * ((M₂ - M₁) / (4 * (p : ℚ) * M₂)) :=
              mul_le_mul_of_nonneg_left ht_le2 (by positivity)
          _ = M₂ - M₁ := by field_simp
      have h2pt : M₁ < M₂ * (1 - 2 * ((p : ℚ) * t)) := by linarith
      have hsq_ge : 1 - 2 * ((p : ℚ) * t) ≤ (1 - (p : ℚ) * t) ^ 2 := by
        nlinarith [sq_nonneg ((p : ℚ) * t)]
      exact lt_of_lt_of_le h2pt (mul_le_mul_of_nonneg_left hsq_ge hM2.le)
    calc M₁ < M₂ * (1 - (p : ℚ) * t) ^ 2 := hstep
      _ ≤ M₂ * ((1 - t) ^ p) ^ 2 := mul_le_mul_of_nonneg_left hsq hM2.le
      _ = M₂ * (1 - t) ^ p * (1 - t) ^ p := by ring
  have hxpow_pos : 0 < x ^ p := pow_pos hx_pos p
  have hcmp : w₁ ^ q * (a₁ + lam₁ * x) ^ p < w₂ ^ q * (a₂ + lam₂ * x) ^ p := by
    calc w₁ ^ q * (a₁ + lam₁ * x) ^ p
        ≤ M₁ * x ^ p * ((1 - t) ^ p)⁻¹ := hrhs
      _ = (M₁ * ((1 - t) ^ p)⁻¹) * x ^ p := by ring
      _ < (M₂ * (1 - t) ^ p) * x ^ p := mul_lt_mul_of_pos_right hmain hxpow_pos
      _ = M₂ * x ^ p * (1 - t) ^ p := by ring
      _ ≤ w₂ ^ q * (a₂ + lam₂ * x) ^ p := hlhs
  exact absurd (hX x hxX) (not_lt.mpr hcmp.le)

theorem power_tie_iff_ratio {a₁ lam₁ w₁ a₂ lam₂ w₂ : ℚ} {p q : ℕ}
    (hp : 0 < p) (_hq : 0 < q) (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂)
    (hw₁ : 0 < w₁) (_hw₂ : 0 < w₂)
    (htie : w₂ ^ q * lam₂ ^ p = w₁ ^ q * lam₁ ^ p) :
    (∃ X : ℚ, ∀ x ≥ X, w₂ ^ q * (a₂ + lam₂ * x) ^ p < w₁ ^ q * (a₁ + lam₁ * x) ^ p) ↔
      a₂ / lam₂ < a₁ / lam₁ := by
  have factor (w a lam x : ℚ) (hlam : 0 < lam) :
      w ^ q * (a + lam * x) ^ p = (w ^ q * lam ^ p) * (a / lam + x) ^ p := by
    have hax : a + lam * x = lam * (a / lam + x) := by field_simp
    rw [hax, mul_pow]
    ring
  have hM1 : 0 < w₁ ^ q * lam₁ ^ p := mul_pos (pow_pos hw₁ q) (pow_pos hl₁ p)
  constructor
  · rintro ⟨X, hX⟩
    set x := max X (|a₁ / lam₁| + |a₂ / lam₂| + 1)
    have hlt := hX x (le_max_left _ _)
    rw [factor w₂ a₂ lam₂ x hl₂, factor w₁ a₁ lam₁ x hl₁, htie] at hlt
    have hpow : (a₂ / lam₂ + x) ^ p < (a₁ / lam₁ + x) ^ p :=
      (mul_lt_mul_iff_right₀ hM1).mp hlt
    have hx1 : 0 ≤ a₁ / lam₁ + x := by
      have : -|a₁ / lam₁| ≤ a₁ / lam₁ := neg_abs_le _
      have : |a₁ / lam₁| + |a₂ / lam₂| + 1 ≤ x := le_max_right _ _
      have : 0 ≤ |a₂ / lam₂| := abs_nonneg _
      linarith
    have hx2 : 0 ≤ a₂ / lam₂ + x := by
      have : -|a₂ / lam₂| ≤ a₂ / lam₂ := neg_abs_le _
      have : |a₁ / lam₁| + |a₂ / lam₂| + 1 ≤ x := le_max_right _ _
      have : 0 ≤ |a₁ / lam₁| := abs_nonneg _
      linarith
    have hbase : a₂ / lam₂ + x < a₁ / lam₁ + x := by
      by_contra hle
      push Not at hle
      exact absurd hpow (not_lt.mpr (pow_le_pow_left₀ hx1 hle p))
    linarith
  · intro hrat
    refine ⟨|a₁ / lam₁| + |a₂ / lam₂| + 1, fun x hx => ?_⟩
    rw [factor w₂ a₂ lam₂ x hl₂, factor w₁ a₁ lam₁ x hl₁, htie]
    apply mul_lt_mul_of_pos_left _ hM1
    have hx2 : 0 ≤ a₂ / lam₂ + x := by
      have : -|a₂ / lam₂| ≤ a₂ / lam₂ := neg_abs_le _
      have : 0 ≤ |a₁ / lam₁| := abs_nonneg _
      linarith
    exact pow_lt_pow_left₀ (by linarith) hx2 (by omega)

theorem power_rank_leading_and_tie {a₁ lam₁ w₁ a₂ lam₂ w₂ : ℚ} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (h : ∃ X : ℚ, ∀ x ≥ X, w₂ ^ q * (a₂ + lam₂ * x) ^ p < w₁ ^ q * (a₁ + lam₁ * x) ^ p) :
    w₂ ^ q * lam₂ ^ p < w₁ ^ q * lam₁ ^ p ∨
      (w₂ ^ q * lam₂ ^ p = w₁ ^ q * lam₁ ^ p ∧ a₂ / lam₂ < a₁ / lam₁) := by
  have hle := power_ratio_lt_of_eventual hp hq hl₁ hl₂ hw₁ hw₂ h
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, (power_tie_iff_ratio hp hq hl₁ hl₂ hw₁ hw₂ heq).mp h⟩

/-- No sequence drawn from a finite set of positive `(fee, helper)` pairs
`(w, (a, lam)) ∈ F × H` can strictly descend at all sufficiently large `x` under any
positive rational power rank `(w(c))^q * c^p`. -/
theorem no_finite_power_fee_cover {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (F : Finset ℚ) (hF : ∀ w ∈ F, 0 < w)
    (H : Finset (ℚ × ℚ))
    (w a lam : ℕ → ℚ)
    (hwF : ∀ t, w t ∈ F)
    (hH : ∀ t, (a t, lam t) ∈ H)
    (hl : ∀ t, 0 < lam t) :
    ¬ ∀ t, ∃ X : ℚ, ∀ x ≥ X,
        (w (t + 1)) ^ q * (a (t + 1) + lam (t + 1) * x) ^ p <
          (w t) ^ q * (a t + lam t * x) ^ p := by
  intro hdesc
  -- The set S of pairs (w^q * lam^p, a / lam) realized by F × H is finite,
  -- whereas the sequence t ↦ (w t^q * lam t^p, a t / lam t) is strictly decreasing in Prod.Lex.
  let f : ℚ × ℚ × ℚ → ℚ × ℚ := fun ⟨w₀, a₀, l₀⟩ => (w₀ ^ q * l₀ ^ p, a₀ / l₀)
  let S : Finset (ℚ × ℚ) := (F ×ˢ H).image f
  have hmem : ∀ t, (w t ^ q * lam t ^ p, a t / lam t) ∈ S := by
    intro t
    exact Finset.mem_image.mpr ⟨(w t, a t, lam t), Finset.mem_product.mpr ⟨hwF t, hH t⟩, rfl⟩
  have hstrict : ∀ s t, s < t →
      (w t ^ q * lam t ^ p < w s ^ q * lam s ^ p ∨
        (w t ^ q * lam t ^ p = w s ^ q * lam s ^ p ∧ a t / lam t < a s / lam s)) := by
    intro s t hst
    obtain ⟨k, rfl⟩ : ∃ k, t = s + (k + 1) := ⟨t - s - 1, by omega⟩
    induction k with
    | zero =>
        exact power_rank_leading_and_tie hp hq (hl s) (hl (s + 1))
          (hF _ (hwF s)) (hF _ (hwF (s + 1))) (hdesc s)
    | succ k ih =>
        have hprev := ih (by omega)
        have hstep := power_rank_leading_and_tie hp hq (hl (s + (k + 1)))
          (hl (s + (k + 1 + 1))) (hF _ (hwF (s + (k + 1))))
          (hF _ (hwF (s + (k + 1 + 1)))) (hdesc (s + (k + 1)))
        rcases hprev with h1 | ⟨e1, h1'⟩
        · rcases hstep with h2 | ⟨e2, _⟩
          · exact Or.inl (lt_trans h2 h1)
          · exact Or.inl (e2.symm ▸ h1)
        · rcases hstep with h2 | ⟨e2, h2'⟩
          · exact Or.inl (e1 ▸ h2)
          · exact Or.inr ⟨e2.trans e1, lt_trans h2' h1'⟩
  have hinj : Function.Injective (fun t => (w t ^ q * lam t ^ p, a t / lam t)) := by
    intro s t heq
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · rcases hstrict s t hlt with h1 | ⟨_, h2⟩
      · have := congrArg Prod.fst heq; linarith
      · have := congrArg Prod.snd heq; linarith
    · rfl
    · rcases hstrict t s hgt with h1 | ⟨_, h2⟩
      · have := congrArg Prod.fst heq; linarith
      · have := congrArg Prod.snd heq; linarith
  have himg_card :
      ((Finset.range (S.card + 1)).image (fun t => (w t ^ q * lam t ^ p, a t / lam t))).card ≤
        S.card :=
    Finset.card_le_card (Finset.image_subset_iff.mpr (fun t _ => hmem t))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at himg_card
  omega

/-! ### Exact 2-adic Escape Chain on `shortcutStep` -/

/-- `twoAdicChain t X = 3 * 2^(6*t) * X - 2^(6*t+1)` (`c_t(X)` in `ℕ`). -/
def twoAdicChain (t X : ℕ) : ℕ :=
  3 * 2 ^ (6 * t) * X - 2 ^ (6 * t + 1)

theorem twoAdicChain_pos {t X : ℕ} (hX : 0 < X) : 0 < twoAdicChain t X := by
  unfold twoAdicChain
  have h1 : 2 ^ (6 * t + 1) = 2 * 2 ^ (6 * t) := by rw [pow_succ]; ring
  have h2 : 3 * 2 ^ (6 * t) * X ≥ 3 * 2 ^ (6 * t) :=
    Nat.le_mul_of_pos_right _ hX
  have h3 : 0 < 2 ^ (6 * t) := Nat.pos_of_ne_zero (by positivity)
  omega

private theorem shortcutStep_even {n : ℕ} (h : Even n) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [ite_eq_left h]

private theorem shortcutStep_odd {n : ℕ} (h : ¬ Even n) :
    shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [ite_eq_right h]

theorem shortcutStep_iterate_mul_pow_two (k m : ℕ) :
    shortcutStep^[k] (2 ^ k * m) = m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, pow_succ']
      have hev : Even (2 * (2 ^ k * m)) := ⟨2 ^ k * m, by ring⟩
      have hmul : 2 * 2 ^ k * m = 2 * (2 ^ k * m) := by ring
      rw [hmul, shortcutStep_even hev, Nat.mul_div_cancel_left _ (by decide)]
      exact ih m

theorem two_adic_escape_step (t X : ℕ) :
    shortcutStep^[6] (twoAdicChain (t + 1) X) = twoAdicChain t X := by
  have hrel : twoAdicChain (t + 1) X = 2 ^ 6 * twoAdicChain t X := by
    unfold twoAdicChain
    have ha : 6 * (t + 1) = 6 + 6 * t := by ring
    rw [show 6 * (t + 1) + 1 = 6 + (6 * t + 1) by ring, ha, pow_add, pow_add]
    have hmul : 3 * (2 ^ 6 * 2 ^ (6 * t)) * X = 2 ^ 6 * (3 * 2 ^ (6 * t) * X) := by ring
    rw [hmul, ← Nat.mul_sub_left_distrib]
  rw [hrel, shortcutStep_iterate_mul_pow_two]

theorem two_adic_escape_anchor {t X : ℕ} (hX : 0 < X)
    (hdvd : 2 ^ (6 * t + 1) ∣ X) :
    shortcutStep^[6 * t + 1] (twoAdicChain t X) = shortcutStep^[5] (16 * X - 12) := by
  obtain ⟨u, rfl⟩ := hdvd
  have hu : 0 < u := by
    by_contra hu0
    simp [show u = 0 by omega] at hX
  have hpow : 3 * 2 ^ (6 * t) * (2 ^ (6 * t + 1) * u) - 2 ^ (6 * t + 1) =
      2 ^ (6 * t + 1) * (3 * (2 ^ (6 * t) * u) - 1) := by
    have h1 : 3 * 2 ^ (6 * t) * (2 ^ (6 * t + 1) * u) =
        2 ^ (6 * t + 1) * (3 * (2 ^ (6 * t) * u)) := by ring
    rw [h1]
    nth_rw 2 [show 2 ^ (6 * t + 1) = 2 ^ (6 * t + 1) * 1 by ring]
    rw [← Nat.mul_sub_left_distrib]
  have hleft : shortcutStep^[6 * t + 1] (twoAdicChain t (2 ^ (6 * t + 1) * u)) =
      3 * (2 ^ (6 * t) * u) - 1 := by
    unfold twoAdicChain
    rw [hpow, shortcutStep_iterate_mul_pow_two]
  have hx : 2 ^ (6 * t + 1) * u = 2 * (2 ^ (6 * t) * u) := by rw [pow_succ']; ring
  set Z := 2 ^ (6 * t) * u
  have hZ : 0 < Z := mul_pos (Nat.pos_of_ne_zero (by positivity)) hu
  have hright : shortcutStep^[5] (16 * (2 * Z) - 12) = 3 * Z - 1 := by
    have h1 : shortcutStep (16 * (2 * Z) - 12) = 16 * Z - 6 := by
      have : 16 * (2 * Z) - 12 = 2 * (16 * Z - 6) := by omega
      rw [this, shortcutStep_even ⟨16 * Z - 6, by ring⟩]
      omega
    have h2 : shortcutStep (16 * Z - 6) = 8 * Z - 3 := by
      have : 16 * Z - 6 = 2 * (8 * Z - 3) := by omega
      rw [this, shortcutStep_even ⟨8 * Z - 3, by ring⟩]
      omega
    have h3 : shortcutStep (8 * Z - 3) = 12 * Z - 4 := by
      have hodd : ¬ Even (8 * Z - 3) := by rw [Nat.even_iff]; omega
      rw [shortcutStep_odd hodd]
      omega
    have h4 : shortcutStep (12 * Z - 4) = 6 * Z - 2 := by
      have : 12 * Z - 4 = 2 * (6 * Z - 2) := by omega
      rw [this, shortcutStep_even ⟨6 * Z - 2, by ring⟩]
      omega
    have h5 : shortcutStep (6 * Z - 2) = 3 * Z - 1 := by
      have : 6 * Z - 2 = 2 * (3 * Z - 1) := by omega
      rw [this, shortcutStep_even ⟨3 * Z - 1, by ring⟩]
      omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [h1, h2, h3, h4, h5]
  rw [hleft, hx, hright]

/-- With `2`-adic discount factor `β = 1/3`, the slope weight `(1/3)^(6*t+1) * (3 * 2^(6*t))`
equals `(64 / 729)^t`, which becomes smaller than any `ε > 0`. -/
theorem two_adic_escape_weight_vanishes (ε : ℚ) (hε : 0 < ε) :
    ∃ t : ℕ, (1 / 3 : ℚ) ^ (6 * t + 1) * (3 * (2 : ℚ) ^ (6 * t)) < ε := by
  have hpow_eq : ∀ t : ℕ,
      (1 / 3 : ℚ) ^ (6 * t + 1) * (3 * (2 : ℚ) ^ (6 * t)) = (64 / 729 : ℚ) ^ t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
        rw [show 6 * (t + 1) + 1 = (6 * t + 1) + 6 by ring,
          show 6 * (t + 1) = 6 * t + 6 by ring]
        rw [pow_add (1 / 3 : ℚ) (6 * t + 1) 6, pow_add (2 : ℚ) (6 * t) 6]
        calc
          (1 / 3 : ℚ) ^ (6 * t + 1) * (1 / 3 : ℚ) ^ 6 * (3 * ((2 : ℚ) ^ (6 * t) * (2 : ℚ) ^ 6))
              = ((1 / 3 : ℚ) ^ 6 * (2 : ℚ) ^ 6) *
                  ((1 / 3 : ℚ) ^ (6 * t + 1) * (3 * (2 : ℚ) ^ (6 * t))) := by ring
          _ = (64 / 729 : ℚ) * (64 / 729 : ℚ) ^ t := by
                rw [ih]; norm_num
          _ = (64 / 729 : ℚ) ^ (t + 1) := by rw [pow_succ']
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (64 / 729 : ℚ) < 1)
  exact ⟨t, by rw [hpow_eq]; exact ht⟩

/-! ### Exact Stopping-Time Escape Chain on `shortcutStep` -/

/-- `stopTimeChain N t X = 4 * 2^(6*(N-t)) * 3^(6*t+1) * X - 512`. -/
def stopTimeChain (N t X : ℕ) : ℕ :=
  4 * 2 ^ (6 * (N - t)) * 3 ^ (6 * t + 1) * X - 512

private theorem shortcutStep_two_mul_sub_one {a : ℕ} (ha : 0 < a) :
    shortcutStep (2 * a - 1) = 3 * a - 1 := by
  have hodd : ¬ Even (2 * a - 1) := by rw [Nat.even_iff]; omega
  rw [shortcutStep_odd hodd]
  omega

theorem stop_time_escape_step {N t X : ℕ} (ht : t < N) (hX : 0 < X) (hdvd : 128 ∣ X) :
    shortcutStep^[15] (stopTimeChain N t X) = shortcutStep^[9] (stopTimeChain N (t + 1) X) := by
  obtain ⟨u, rfl⟩ := hdvd
  have hu : 0 < u := by
    by_contra hu0
    simp [show u = 0 by omega] at hX
  set B := 2 ^ (6 * (N - t - 1)) * 3 ^ (6 * t + 1) * u
  have hB : 0 < B := by positivity
  have hNsub : 6 * (N - t) = 6 + 6 * (N - t - 1) := by omega
  have hleft_eq : stopTimeChain N t (128 * u) = 2 ^ 9 * (64 * B - 1) := by
    unfold stopTimeChain
    rw [hNsub, pow_add]
    have hmul : 4 * (2 ^ 6 * 2 ^ (6 * (N - t - 1))) * 3 ^ (6 * t + 1) * (128 * u) =
        2 ^ 9 * (64 * B) := by
      dsimp [B]
      ring
    rw [hmul, show (512 : ℕ) = 2 ^ 9 * 1 by decide, ← Nat.mul_sub_left_distrib]
  have hright_eq : stopTimeChain N (t + 1) (128 * u) = 2 ^ 9 * (729 * B - 1) := by
    unfold stopTimeChain
    have hN1 : N - (t + 1) = N - t - 1 := by omega
    have ht1 : 6 * (t + 1) + 1 = (6 * t + 1) + 6 := by ring
    rw [hN1, ht1, pow_add]
    have hmul : 4 * 2 ^ (6 * (N - t - 1)) * (3 ^ (6 * t + 1) * 3 ^ 6) * (128 * u) =
        2 ^ 9 * (729 * B) := by
      rw [show (3 ^ 6 : ℕ) = 729 by decide]
      dsimp [B]
      ring
    rw [hmul, show (512 : ℕ) = 2 ^ 9 * 1 by decide, ← Nat.mul_sub_left_distrib]
  have h9L : shortcutStep^[9] (stopTimeChain N t (128 * u)) = 64 * B - 1 := by
    rw [hleft_eq, shortcutStep_iterate_mul_pow_two]
  have h9R : shortcutStep^[9] (stopTimeChain N (t + 1) (128 * u)) = 729 * B - 1 := by
    rw [hright_eq, shortcutStep_iterate_mul_pow_two]
  have h6 : shortcutStep^[6] (64 * B - 1) = 729 * B - 1 := by
    have s1 : shortcutStep (64 * B - 1) = 96 * B - 1 := by
      rw [show 64 * B - 1 = 2 * (32 * B) - 1 by omega]
      rw [shortcutStep_two_mul_sub_one (by omega)]; omega
    have s2 : shortcutStep (96 * B - 1) = 144 * B - 1 := by
      rw [show 96 * B - 1 = 2 * (48 * B) - 1 by omega]
      rw [shortcutStep_two_mul_sub_one (by omega)]; omega
    have s3 : shortcutStep (144 * B - 1) = 216 * B - 1 := by
      rw [show 144 * B - 1 = 2 * (72 * B) - 1 by omega]
      rw [shortcutStep_two_mul_sub_one (by omega)]; omega
    have s4 : shortcutStep (216 * B - 1) = 324 * B - 1 := by
      rw [show 216 * B - 1 = 2 * (108 * B) - 1 by omega]
      rw [shortcutStep_two_mul_sub_one (by omega)]; omega
    have s5 : shortcutStep (324 * B - 1) = 486 * B - 1 := by
      rw [show 324 * B - 1 = 2 * (162 * B) - 1 by omega]
      rw [shortcutStep_two_mul_sub_one (by omega)]; omega
    have s6 : shortcutStep (486 * B - 1) = 729 * B - 1 := by
      rw [show 486 * B - 1 = 2 * (243 * B) - 1 by omega]
      rw [shortcutStep_two_mul_sub_one (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s1, s2, s3, s4, s5, s6]
  rw [show (15 : ℕ) = 6 + 9 by decide, Function.iterate_add_apply, h9L, h6, h9R]

#print axioms crossing_power_lower_bound
#print axioms power_rank_leading_and_tie
#print axioms no_finite_power_fee_cover
#print axioms two_adic_escape_step
#print axioms two_adic_escape_anchor
#print axioms two_adic_escape_weight_vanishes
#print axioms stop_time_escape_step

end CollatzConjecture.ValuationFeeBoundary
