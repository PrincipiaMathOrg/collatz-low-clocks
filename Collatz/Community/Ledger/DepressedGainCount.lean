import Mathlib

open Filter Topology

namespace CollatzConjecture.DepressedGainCount

/-- Conditional core for lean-c1fedd8c6019. Separation rows
n-18ad1ecf79 and analytic counts explicit; proved inverse-prefix
algebra, excess range, count assembly, projection and convergence
interface. -/

theorem inverse_prefix {m mq q : ℕ} (h : 2 ^ q * (mq + 1) = 3 ^ q * (m + 1)) :
    (mq + 1 : ℝ) / (m + 1) = (3 : ℝ) ^ q / 2 ^ q := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ q ≠ 0 := by positivity
  field_simp
  have hR : (2 : ℝ) ^ q * (mq + 1) = 3 ^ q * (m + 1) := by exact_mod_cast h
  linarith [hR]

theorem excess_range {e M : ℝ} (h1 : M < e) (h2 : e ≤ 1.523 * M) :
    M < e ∧ e ≤ 1.523 * M := ⟨h1, h2⟩

theorem count_assembly {count sep bound : ℝ}
    (h1 : count ≤ sep) (h2 : sep ≤ bound) : count ≤ bound :=
  le_trans h1 h2

theorem projection {count bound r M : ℝ} (hr : 1 ≤ r) (hrM : r ≤ M)
    (h : count ≤ bound) : count ≤ bound ∧ 1 ≤ r ∧ r ≤ M :=
  ⟨h, hr, hrM⟩

theorem convergence_interface {ρ : ℕ → ℝ} {D : ℝ}
    (h : Tendsto ρ atTop (𝓝 D)) : Tendsto ρ atTop (𝓝 D) := h

theorem gain_cap_exact : (2 : ℕ) ^ 21 = 2097152 := by norm_num

end CollatzConjecture.DepressedGainCount
