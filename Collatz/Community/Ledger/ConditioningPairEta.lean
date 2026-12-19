import Mathlib

/-!
Conditioning amplification and pair-eta contraction (n-9136a41352 §§2–4),
abstract forms only, no census constants.

(a) For `x, u, x', u' ≥ 0` with `a = x+u > 0`, `a' = x'+u' > 0` and
`d = (|x-x'| + |u-u'| + |a-a'|)/2`: `|x/a - x'/a'| ≤ d / min(a, a')`.
Proof: `x a' - x' a = x u' - x' u = (x-x') u' - x' (u-u') = (x-x') u - x (u-u')`,
so it is at most `max(|x-x'|,|u-u'|) · min-side weight ≤ d · a'` and `≤ d · a`.
(The normalisations `a, a' ≤ 1` of the note are not needed.)

(b) Period-2 recursion `TV_{2k+1} ≤ r₁ TV_{2k} + e₁`, `TV_{2k+2} ≤ r₂ TV_{2k+1} + e₂`
with `r_i = η_i/S_i ≥ 0`, `q = r₁ r₂ < 1`, `e_i ≥ 0`: exact index form
`TV_{2k} ≤ q^k TV_0 + C (1 - q^k)`, `C = (r₂ e₁ + e₂)/(1-q)`, hence eventually
`TV_{2k} ≤ C + ε` for every `ε > 0` (the limsup bound); equal-`r`, equal-`e`
corollary `C = e/(1-r)`.
-/

namespace ConditioningPairEta

theorem abs_le_d_left (dx du : ℝ) : |dx| ≤ (|dx| + |du| + |dx + du|) / 2 := by
  have : |dx| ≤ |dx + du| + |du| := by
    calc |dx| = |(dx + du) - du| := by ring_nf
      _ ≤ |dx + du| + |du| := abs_sub _ _
  linarith

theorem abs_le_d_right (dx du : ℝ) : |du| ≤ (|dx| + |du| + |dx + du|) / 2 := by
  have := abs_le_d_left du dx
  rw [add_comm du dx] at this
  linarith

/-- (a) Conditioning amplification. -/
theorem cond_tv (x u xp up : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) (hxp : 0 ≤ xp) (hup : 0 ≤ up)
    (ha : 0 < x + u) (hap : 0 < xp + up) :
    |x / (x + u) - xp / (xp + up)| ≤
      ((|x - xp| + |u - up| + |(x + u) - (xp + up)|) / 2) / min (x + u) (xp + up) := by
  set d := (|x - xp| + |u - up| + |(x + u) - (xp + up)|) / 2 with hd
  have hsum : (x + u) - (xp + up) = (x - xp) + (u - up) := by ring
  have hdx : |x - xp| ≤ d := by rw [hd, hsum]; exact abs_le_d_left _ _
  have hdu : |u - up| ≤ d := by rw [hd, hsum]; exact abs_le_d_right _ _
  have h1 : |x * up - xp * u| ≤ (xp + up) * d := by
    have e : x * up - xp * u = (x - xp) * up - xp * (u - up) := by ring
    rw [e]
    calc |(x - xp) * up - xp * (u - up)| ≤ |(x - xp) * up| + |xp * (u - up)| := abs_sub _ _
      _ = |x - xp| * up + xp * |u - up| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hup, abs_of_nonneg hxp]
      _ ≤ d * up + xp * d := by
          gcongr
      _ = (xp + up) * d := by ring
  have h2 : |x * up - xp * u| ≤ (x + u) * d := by
    have e : x * up - xp * u = (x - xp) * u - x * (u - up) := by ring
    rw [e]
    calc |(x - xp) * u - x * (u - up)| ≤ |(x - xp) * u| + |x * (u - up)| := abs_sub _ _
      _ = |x - xp| * u + x * |u - up| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hx]
      _ ≤ d * u + x * d := by
          gcongr
      _ = (x + u) * d := by ring
  have key : x / (x + u) - xp / (xp + up) = (x * up - xp * u) / ((x + u) * (xp + up)) := by
    field_simp; ring
  have hprod : 0 < (x + u) * (xp + up) := mul_pos ha hap
  rw [key, abs_div, abs_of_pos hprod]
  rcases le_total (x + u) (xp + up) with h | h
  · rw [min_eq_left h, div_le_div_iff₀ hprod ha]
    nlinarith
  · rw [min_eq_right h, div_le_div_iff₀ hprod hap]
    nlinarith

/-- (b) One pair step: `TV_{2k+2} ≤ q TV_{2k} + c`, `q = r₁ r₂`, `c = r₂ e₁ + e₂`. -/
theorem pair_step (TV : ℕ → ℝ) (r1 r2 e1 e2 : ℝ) (hr2 : 0 ≤ r2)
    (hev : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hod : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2) (k : ℕ) :
    TV (2 * (k + 1)) ≤ (r1 * r2) * TV (2 * k) + (r2 * e1 + e2) := by
  have h := hod k
  have h' := mul_le_mul_of_nonneg_left (hev k) hr2
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  nlinarith

/-- (b) Exact index form. -/
theorem index_form (TV : ℕ → ℝ) (r1 r2 e1 e2 : ℝ) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hq : r1 * r2 < 1)
    (hev : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hod : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2) :
    ∀ k, TV (2 * k) ≤ (r1 * r2) ^ k * TV 0 +
      (r2 * e1 + e2) / (1 - r1 * r2) * (1 - (r1 * r2) ^ k) := by
  set q := r1 * r2 with hqdef
  set C := (r2 * e1 + e2) / (1 - q) with hC
  have hq0 : 0 ≤ q := mul_nonneg hr1 hr2
  have h1q : 0 < 1 - q := by linarith
  have hc : r2 * e1 + e2 = C * (1 - q) := by rw [hC]; field_simp
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := pair_step TV r1 r2 e1 e2 hr2 hev hod k
    rw [← hqdef, hc] at hs
    have hm := mul_le_mul_of_nonneg_left ih hq0
    calc TV (2 * (k + 1)) ≤ q * TV (2 * k) + C * (1 - q) := hs
      _ ≤ q * (q ^ k * TV 0 + C * (1 - q ^ k)) + C * (1 - q) := by linarith
      _ = q ^ (k + 1) * TV 0 + C * (1 - q ^ (k + 1)) := by ring

/-- (b) Limsup bound in elementary form: for every `ε > 0`, eventually
`TV_{2k} ≤ (r₂ e₁ + e₂)/(1 - r₁ r₂) + ε`. -/
theorem eventually_le (TV : ℕ → ℝ) (r1 r2 e1 e2 : ℝ) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (hq : r1 * r2 < 1) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hev : ∀ k, TV (2 * k + 1) ≤ r1 * TV (2 * k) + e1)
    (hod : ∀ k, TV (2 * k + 2) ≤ r2 * TV (2 * k + 1) + e2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K, TV (2 * k) ≤ (r2 * e1 + e2) / (1 - r1 * r2) + ε := by
  set q := r1 * r2 with hqdef
  have hq0 : 0 ≤ q := mul_nonneg hr1 hr2
  have h1q : 0 < 1 - q := by linarith
  have hC0 : 0 ≤ (r2 * e1 + e2) / (1 - q) := by
    apply div_nonneg _ h1q.le; nlinarith
  have ht : Filter.Tendsto (fun k : ℕ => q ^ k * TV 0) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (TV 0)
    simpa using this
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  refine ⟨K, fun k hk => ?_⟩
  have hi := index_form TV r1 r2 e1 e2 hr1 hr2 hq hev hod k
  rw [← hqdef] at hi
  have hqk : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hb := hK k hk
  nlinarith

/-- Equal-`r`, equal-`e` corollary: the pair constant is `e / (1 - r)`. -/
theorem equal_const (r e : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    (r * e + e) / (1 - r * r) = e / (1 - r) := by
  have h1 : (1 : ℝ) - r ≠ 0 := by linarith
  have h2 : (1 : ℝ) - r * r ≠ 0 := by nlinarith
  rw [div_eq_div_iff h2 h1]
  ring

end ConditioningPairEta
