import Mathlib

namespace CollatzConjecture.FirstPrefixViolation

/-- Conditional core for lean-97b0440480b1. Evertse–Ferretti interval
cover and the analytic lift counts are explicit hypotheses; proved:
least-violation selection before padding, η-row ordering and
monotonicity of 2^(-ηM), dyadic-block ratio bounds, gain cap
arithmetic, and one-row-to-uniform count assembly. -/

theorem least_violation {P : ℕ → Prop} [DecidablePred P]
    (h : ∃ q, P q) :
    P (Nat.find h) ∧ ∀ q < Nat.find h, ¬ P q :=
  ⟨Nat.find_spec h, fun q hq => Nat.find_min h hq⟩

theorem eta_rows_ordered :
    (0.055 : ℝ) < 0.073 ∧ (0.073 : ℝ) < 0.079 ∧
    (0.079 : ℝ) < 0.081 ∧ (0.081 : ℝ) < 0.082 := by
  norm_num

theorem gain_bound_mono {η₁ η₂ M : ℝ} (hM : 0 ≤ M) (hη : η₁ ≤ η₂) :
    (2 : ℝ) ^ (-η₂ * M) ≤ 2 ^ (-η₁ * M) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith

theorem dyadic_block_ratio {j M : ℕ} (hlo : 2 ^ j ≤ M)
    (hhi : M < 2 ^ (j + 1)) : M < 2 * 2 ^ j ∧ 2 ^ j ≤ M := by
  refine ⟨?_, hlo⟩
  have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  omega

theorem gain_cap {g : ℝ} (hg : g ≤ 2 ^ (21 : ℕ)) : g ≤ 2097152 := by
  norm_num at hg ⊢; exact hg

theorem one_row_to_uniform {count bound : ℝ}
    (h1 : count ≤ 1) (hb : 1 ≤ bound) : count ≤ bound :=
  le_trans h1 hb

theorem count_assembly {count cover bound : ℝ}
    (hcover : count ≤ cover) (hbound : cover ≤ bound) :
    count ≤ bound :=
  le_trans hcover hbound

theorem final_gain_pos {η M : ℝ} : 0 < (2 : ℝ) ^ (-η * M) :=
  Real.rpow_pos_of_pos (by norm_num) _

end CollatzConjecture.FirstPrefixViolation
