import Collatz.Community.Ledger.GuardedGapChildBounds

/-!
# Guarded gap: square-root drift and ratio bounds

Items 2-3 of findings note n-1b967c5a34, using the landed
`GuardedGapChildBounds.childA_r` / `childB_r`. With `V = sqrt |r|`:
`(V_A + V_B)/2 ≤ 0.966 V + 0.558`, and for `V > 20` the ratio bounds
`(2+V_A)/(2+V) ≤ 0.74`, `(2+V_B)/(2+V) ≤ 1.225`, hence
`((2+V_A)+(2+V_B))/2 ≤ 0.9825 (2+V)`.
Deterministic drift inputs to the guarded-gap absorption argument;
no probabilistic statement is proved here.
-/

namespace CollatzConjecture.GuardedGapSqrtDrift

open CollatzConjecture.GuardedGapChildBounds

/-- `V = sqrt |r|` for a gap. -/
noncomputable def V (p : ℕ × ℤ) : ℝ := Real.sqrt |(r p : ℝ)|

theorem V_nonneg (p : ℕ × ℤ) : 0 ≤ V p := Real.sqrt_nonneg _

theorem V_sq (p : ℕ × ℤ) : V p ^ 2 = |(r p : ℝ)| := by
  unfold V
  exact Real.sq_sqrt (abs_nonneg _)

theorem sqrt_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    Real.sqrt x ≤ y := by
  rw [Real.sqrt_le_iff]
  exact ⟨hy, h⟩

theorem sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  apply sqrt_le_of_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have h : 0 ≤ 2 * Real.sqrt x * Real.sqrt y := by positivity
  linarith

theorem childA_V_le (p : ℕ × ℤ) :
    V (childA p) ≤ Real.sqrt (|(r p : ℝ)| / 2 + 1 / 6) := by
  obtain ⟨d, g⟩ := p
  unfold V
  apply Real.sqrt_le_sqrt
  have h := childA_r d g
  have h' : (|(r (childA (d, g)) : ℝ)|) ≤ |(r (d, g) : ℝ)| / 2 + 1 / 6 := by
    have h2 : ((|r (childA (d, g))| : ℚ) : ℝ) ≤
        ((|r (d, g)| / 2 + 1 / 6 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    convert h2 using 2 <;> simp [abs_of_nonneg]
  exact h'

theorem childB_V_le (p : ℕ × ℤ) :
    V (childB p) ≤ Real.sqrt ((3 * |(r p : ℝ)| + 1) / 2) := by
  obtain ⟨d, g⟩ := p
  unfold V
  apply Real.sqrt_le_sqrt
  have h := childB_r d g
  have h' : (|(r (childB (d, g)) : ℝ)|) ≤ (3 * |(r (d, g) : ℝ)| + 1) / 2 := by
    have h2 : ((|r (childB (d, g))| : ℚ) : ℝ) ≤
        (((3 * |r (d, g)| + 1) / 2 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    convert h2 using 2 <;> simp [abs_of_nonneg]
  exact h'

/-- Drift bound `(V_A + V_B)/2 ≤ 0.966 V + 0.558`. -/
theorem drift (p : ℕ × ℤ) :
    (V (childA p) + V (childB p)) / 2 ≤ 966 / 1000 * V p + 558 / 1000 := by
  have hV : 0 ≤ V p := V_nonneg p
  have hsq : |(r p : ℝ)| = V p ^ 2 := (V_sq p).symm
  have hA : V (childA p) ≤ V p * (7072 / 10000) + 4083 / 10000 := by
    calc V (childA p) ≤ Real.sqrt (|(r p : ℝ)| / 2 + 1 / 6) := childA_V_le p
      _ ≤ Real.sqrt (|(r p : ℝ)| / 2) + Real.sqrt (1 / 6) :=
          sqrt_add_le (by positivity) (by norm_num)
      _ ≤ V p * (7072 / 10000) + 4083 / 10000 := by
          have h1 : Real.sqrt (|(r p : ℝ)| / 2) ≤ V p * (7072 / 10000) := by
            apply sqrt_le_of_sq (by positivity)
            rw [hsq]
            nlinarith [hV, sq_nonneg (V p)]
          have h2 : Real.sqrt (1 / 6 : ℝ) ≤ 4083 / 10000 := by
            apply sqrt_le_of_sq (by norm_num)
            norm_num
          linarith
  have hB : V (childB p) ≤ V p * (12248 / 10000) + 7072 / 10000 := by
    calc V (childB p) ≤ Real.sqrt ((3 * |(r p : ℝ)| + 1) / 2) :=
          childB_V_le p
      _ ≤ Real.sqrt (3 * |(r p : ℝ)| / 2) + Real.sqrt (1 / 2) := by
          have heq : (3 * |(r p : ℝ)| + 1) / 2 =
              3 * |(r p : ℝ)| / 2 + 1 / 2 := by ring
          rw [heq]
          exact sqrt_add_le (by positivity) (by norm_num)
      _ ≤ V p * (12248 / 10000) + 7072 / 10000 := by
          have h1 : Real.sqrt (3 * |(r p : ℝ)| / 2) ≤
              V p * (12248 / 10000) := by
            apply sqrt_le_of_sq (by positivity)
            rw [hsq]
            nlinarith [hV, sq_nonneg (V p)]
          have h2 : Real.sqrt (1 / 2 : ℝ) ≤ 7072 / 10000 := by
            apply sqrt_le_of_sq (by norm_num)
            norm_num
          linarith
  linarith

/-- Ratio bounds for `V > 20`, and the averaged contraction. -/
theorem ratio_bounds (p : ℕ × ℤ) (hV : 20 < V p) :
    (2 + V (childA p)) / (2 + V p) ≤ 74 / 100 ∧
      (2 + V (childB p)) / (2 + V p) ≤ 1225 / 1000 ∧
      ((2 + V (childA p)) + (2 + V (childB p))) / 2 ≤
        9825 / 10000 * (2 + V p) := by
  have hV0 : 0 ≤ V p := V_nonneg p
  have hsq : |(r p : ℝ)| = V p ^ 2 := (V_sq p).symm
  have hA : V (childA p) ≤ 74 / 100 * V p - 52 / 100 := by
    calc V (childA p) ≤ Real.sqrt (|(r p : ℝ)| / 2 + 1 / 6) := childA_V_le p
      _ ≤ 74 / 100 * V p - 52 / 100 := by
          apply sqrt_le_of_sq (by linarith)
          rw [hsq]
          nlinarith [hV]
  have hB : V (childB p) ≤ 1225 / 1000 * V p + 45 / 100 := by
    calc V (childB p) ≤ Real.sqrt ((3 * |(r p : ℝ)| + 1) / 2) :=
          childB_V_le p
      _ ≤ 1225 / 1000 * V p + 45 / 100 := by
          apply sqrt_le_of_sq (by linarith)
          rw [hsq]
          nlinarith [hV, sq_nonneg (V p)]
  have hpos : (0 : ℝ) < 2 + V p := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith
  · linarith

end CollatzConjecture.GuardedGapSqrtDrift
