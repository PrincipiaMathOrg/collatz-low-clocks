import Mathlib

/- Q(B) 4-phase optimality, STAGE 2: adjacent-swap algebra
(lean-a1ad7c370e95 sharp c, thinking-e). Abstract exact arithmetic only,
building on stage 1 (stage-1 block maps): for affine maps
aff P f x = P*x + (1-P)*f, swapping the order of two blocks
changes the value by (1-P1)*(P2-1)*(f1-f2), independent of x.
Single-step pair signs for A(1/2,-2), C(1/2,c), D(3/2,-c), E(3/2,2)
with 0 < c < 1 (sharp regime included): AC>CA, AD<DA, AE<EA, CD>DC, CE<EC, DE>ED.
Sequence consolidation to 4-phase form, the optimality statement,
and any Q(B)/ChartAsk or Collatz conclusion are NOT established
here. -/

namespace SharpFourPhaseSwaps

/-- Affine map x |-> P*x + (1-P)*f, as in stage 1. -/
def aff (P f x : ℝ) : ℝ := P * x + (1 - P) * f

/-- Adjacent swap: (block1 then block2) minus (block2 then block1)
equals (1-P1)*(P2-1)*(f1-f2), independent of the starting value. -/
theorem swap_diff (P₁ f₁ P₂ f₂ x : ℝ) :
    aff P₂ f₂ (aff P₁ f₁ x) - aff P₁ f₁ (aff P₂ f₂ x)
      = (1 - P₁) * (P₂ - 1) * (f₁ - f₂) := by
  unfold aff
  ring

/-- AC exceeds CA by (2+c)/4. -/
theorem swap_AC (c x : ℝ) :
    aff (1 / 2) c (aff (1 / 2) (-2) x)
      - aff (1 / 2) (-2) (aff (1 / 2) c x) = (2 + c) / 4 := by
  rw [swap_diff]
  ring

/-- AD minus DA equals (c-2)/4, negative for c < 1. -/
theorem swap_AD (c x : ℝ) :
    aff (3 / 2) (-c) (aff (1 / 2) (-2) x)
      - aff (1 / 2) (-2) (aff (3 / 2) (-c) x) = (c - 2) / 4 := by
  rw [swap_diff]
  ring

/-- AE minus EA equals -1. -/
theorem swap_AE (x : ℝ) :
    aff (3 / 2) 2 (aff (1 / 2) (-2) x)
      - aff (1 / 2) (-2) (aff (3 / 2) 2 x) = -1 := by
  rw [swap_diff]
  ring

/-- CD exceeds DC by c/2. -/
theorem swap_CD (c x : ℝ) :
    aff (3 / 2) (-c) (aff (1 / 2) c x)
      - aff (1 / 2) c (aff (3 / 2) (-c) x) = c / 2 := by
  rw [swap_diff]
  ring

/-- CE minus EC equals (c-2)/4, negative for c < 1. -/
theorem swap_CE (c x : ℝ) :
    aff (3 / 2) 2 (aff (1 / 2) c x)
      - aff (1 / 2) c (aff (3 / 2) 2 x) = (c - 2) / 4 := by
  rw [swap_diff]
  ring

/-- DE exceeds ED by (c+2)/4. -/
theorem swap_DE (c x : ℝ) :
    aff (3 / 2) 2 (aff (3 / 2) (-c) x)
      - aff (3 / 2) (-c) (aff (3 / 2) 2 x) = (c + 2) / 4 := by
  rw [swap_diff]
  ring

/-- Sign summary in the regime 0 < c < 1 (includes sharp c>=(2/3)(1-2^-r)): the local-opt order
constraints AC, CD, DE are strict improvements over their swaps,
while AD, AE, CE are strict losses against theirs. -/
theorem swap_signs (c x : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    0 < aff (1 / 2) c (aff (1 / 2) (-2) x)
        - aff (1 / 2) (-2) (aff (1 / 2) c x)
    ∧ aff (3 / 2) (-c) (aff (1 / 2) (-2) x)
        - aff (1 / 2) (-2) (aff (3 / 2) (-c) x) < 0
    ∧ aff (3 / 2) 2 (aff (1 / 2) (-2) x)
        - aff (1 / 2) (-2) (aff (3 / 2) 2 x) < 0
    ∧ 0 < aff (3 / 2) (-c) (aff (1 / 2) c x)
        - aff (1 / 2) c (aff (3 / 2) (-c) x)
    ∧ aff (3 / 2) 2 (aff (1 / 2) c x)
        - aff (1 / 2) c (aff (3 / 2) 2 x) < 0
    ∧ 0 < aff (3 / 2) 2 (aff (3 / 2) (-c) x)
        - aff (3 / 2) (-c) (aff (3 / 2) 2 x) := by
  rw [swap_AC, swap_AD, swap_AE, swap_CD, swap_CE, swap_DE]
  refine ⟨by linarith, by linarith, by norm_num, by linarith,
    by linarith, by linarith⟩

end SharpFourPhaseSwaps
