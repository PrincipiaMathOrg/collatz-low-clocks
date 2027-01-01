import Mathlib.Tactic

/-!
s=12 lower-Lyapunov certificate arithmetic.

Goal constants: `L12 = 1379325/924224`, `max w ≤ 9.474`, implying
`P_j ≥ L12^(j-1)/9.474` for the limit tree.  The regenerable weight
table is not in the goal, so the per-step lift and base bound are
explicit hypotheses; the exact-rational bounds on `L12` and the
induction to `P_j` are proved.  No axioms beyond the standard ones.
-/

namespace S12LowerLyapunov

/-- The rounded s=12 min-lift weight. -/
def L12 : ℚ := 1379325 / 924224

theorem L12_gt_one : 1 < L12 := by norm_num [L12]

theorem L12_bounds : 149 / 100 < L12 ∧ L12 < 150 / 100 := by
  constructor <;> norm_num [L12]

theorem L12_pos : 0 < L12 := by norm_num [L12]

/-- `9.474 = 4737/500` exactly, and its reciprocal bound. -/
theorem max_w_exact : (9474 : ℚ) / 1000 = 4737 / 500 := by norm_num

theorem inv_max_w : (1 : ℚ) / (9474 / 1000) = 500 / 4737 := by norm_num

/-- Main induction: `P (n+1) ≥ L12^n * (500/4737)`, i.e. `P_j ≥ L12^(j-1)/9.474` for `j=n+1`. -/
theorem Pj_lower_succ {P : ℕ → ℚ}
    (hbase : 500 / 4737 ≤ P 1)
    (hlift : ∀ j, L12 * P j ≤ P (j + 1)) :
    ∀ n, L12 ^ n * (500 / 4737) ≤ P (n + 1) := by
  intro n
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
      have hL : (0 : ℚ) ≤ L12 := le_of_lt L12_pos
      calc L12 ^ (n + 1) * (500 / 4737)
          = L12 * (L12 ^ n * (500 / 4737)) := by ring
        _ ≤ L12 * P (n + 1) := mul_le_mul_of_nonneg_left ih hL
        _ ≤ P (n + 1 + 1) := hlift (n + 1)

/-- Growth consequence: since `L12 > 1`, the lower bound is strictly
increasing in `j`. -/
theorem bound_strictMono (n : ℕ) :
    L12 ^ n * (500 / 4737) < L12 ^ (n + 1) * (500 / 4737) := by
  have h1 : (0 : ℚ) < L12 ^ n * (500 / 4737) :=
    mul_pos (pow_pos L12_pos n) (by norm_num)
  have h2 : L12 ^ (n + 1) * (500 / 4737)
      = L12 * (L12 ^ n * (500 / 4737)) := by ring
  rw [h2]
  exact lt_mul_of_one_lt_left h1 L12_gt_one

end S12LowerLyapunov

#print axioms S12LowerLyapunov.Pj_lower_succ
#print axioms S12LowerLyapunov.L12_bounds
