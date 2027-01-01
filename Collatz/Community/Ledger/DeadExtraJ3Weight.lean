import Mathlib

namespace DeadExtraJ3Weight

/-- Dead-extra j3 lower-bound profile: `(16/81) * m / (m + 1/20)`. -/
noncomputable def bound (m : ℝ) : ℝ := (16 / 81) * m / (m + 1 / 20)

theorem bound_pos {m : ℝ} (hm : 0 < m) : 0 < bound m := by
  unfold bound
  positivity

theorem bound_lt {m : ℝ} (hm : 0 < m) : bound m < 16 / 81 := by
  unfold bound
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < m + 1 / 20)]
  nlinarith

theorem bound_eq {m : ℝ} (hm : m ≠ -1 / 20) :
    bound m = 16 / 81 - (4 / 405) / (m + 1 / 20) := by
  unfold bound
  have hne : m + 1 / 20 ≠ 0 := by
    intro h; apply hm; linarith
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hne]
  ring

theorem bound_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    bound a ≤ bound b := by
  rw [bound_eq (ne_of_gt (by linarith : (-1/20:ℝ) < a)), bound_eq (ne_of_gt (by linarith : (-1/20:ℝ) < b))]
  have h1 : (0:ℝ) < a + 1 / 20 := by positivity
  have h2 : a + 1 / 20 ≤ b + 1 / 20 := by linarith
  have h3 : (4 / 405 : ℝ) / (b + 1 / 20) ≤ (4 / 405) / (a + 1 / 20) :=
    div_le_div_of_nonneg_left (by norm_num) h1 h2
  linarith

theorem bound_ge_half {m : ℝ} (hm : 1 / 20 ≤ m) : 8 / 81 ≤ bound m := by
  have h := bound_mono (a := 1 / 20) (b := m) (by norm_num) hm
  have hb : bound (1 / 20) = 8 / 81 := by
    unfold bound; norm_num
  rw [hb] at h
  exact h

/-- Dichotomy consumer form: any weight either clears the dead-extra
profile or lies strictly below it; in the clearing case the explicit
lower bound is available. Census identification of `w` with the actual
j3 weight remains an explicit hypothesis at the call site. -/
theorem dichotomy (w m : ℝ) :
    bound m ≤ w ∨ w < bound m := by
  by_cases h : bound m ≤ w
  · exact Or.inl h
  · exact Or.inr (not_le.mp h)

theorem w_ge_of_clears {w m : ℝ} (h : bound m ≤ w) :
    (16 / 81) * m / (m + 1 / 20) ≤ w := h

/-- Finite signed affine digit recursion bound: if deviations satisfy
`d (k+1) ≤ q * d k + e` with `0 ≤ q`, then unrolling `n` steps gives
the geometric bound. This is the finite version; no limit is claimed. -/
theorem recursion_le (d : ℕ → ℝ) (q e : ℝ) (hq : 0 ≤ q)
    (hstep : ∀ k, d (k + 1) ≤ q * d k + e) :
    ∀ n, d n ≤ q ^ n * d 0 + e * ∑ i ∈ Finset.range n, q ^ i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc d (n + 1) ≤ q * d n + e := hstep n
      _ ≤ q * (q ^ n * d 0 + e * ∑ i ∈ Finset.range n, q ^ i) + e := by
          have := mul_le_mul_of_nonneg_left ih hq
          linarith
      _ = q ^ (n + 1) * d 0 + e * ∑ i ∈ Finset.range (n + 1), q ^ i := by
          have hsum : (∑ i ∈ Finset.range n, q ^ (i + 1))
              = q * ∑ i ∈ Finset.range n, q ^ i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [Finset.sum_range_succ', hsum]
          simp [pow_succ]
          ring

theorem recursion_le_of_contraction (d : ℕ → ℝ) (q e : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (he : 0 ≤ e)
    (hstep : ∀ k, d (k + 1) ≤ q * d k + e) (n : ℕ) :
    d n ≤ q ^ n * d 0 + e / (1 - q) := by
  have h := recursion_le d q e hq0 hstep n
  have hsum : ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
    have hgeom : (∑ i ∈ Finset.range n, q ^ i) * (1 - q) = 1 - q ^ n := by
      rw [geom_sum_mul_neg] <;> ring_nf <;> simp [pow_succ]
    have hpos : (0:ℝ) < 1 - q := by linarith
    have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
    rw [le_div_iff₀ hpos]
    nlinarith [hgeom]
  have := mul_le_mul_of_nonneg_left hsum he
  have heq : e * (1 / (1 - q)) = e / (1 - q) := by ring
  linarith

end DeadExtraJ3Weight
