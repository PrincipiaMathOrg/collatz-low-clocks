import Mathlib.Analysis.SpecificLimits.Basic
import Collatz.Ledger.MixedResiduesMore

/-! Arithmetic of the S-cover obstruction (n-a500a5137d, n-cb721572e8).
The obstructed classes have densities `2^-(18+3m)`, `m ≥ 0`, with total `1/229376`; the census
ratios at `k = 21, 22`; and two sparse buyers (`≡ 10 mod 144`) whose arms merge at equal clocks. -/
namespace CollatzConjecture.SCoverObstructionArithmetic
open Finset

/-- Finite form in `ℕ`: `229376 * Σ_{m<N} 8^m + 32768 = 32768 * 8^N`. -/
theorem geom_density (N : ℕ) : 229376 * (∑ m ∈ range N, 8^m) + 32768 = 32768 * 8^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, add_right_comm, ih, pow_succ]
    ring

/-- Partial sums in `ℚ`: `Σ_{m<N} 2^-(18+3m) = 1/229376 - 1/(229376*8^N)`. -/
theorem partial_sum (N : ℕ) :
    ∑ m ∈ range N, (1:ℚ)/2^(18+3*m) = 1/229376 - 1/(229376*8^N) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have h8 : (2:ℚ)^(18+3*N) = 262144 * 8^N := by rw [pow_add, pow_mul]; norm_num
    rw [sum_range_succ, ih, h8, pow_succ]
    field_simp
    ring

/-- Every partial sum lies strictly below the limit. -/
theorem partial_below (N : ℕ) : ∑ m ∈ range N, (1:ℚ)/2^(18+3*m) < 1/229376 := by
  rw [partial_sum]
  have : (0:ℚ) < 1/(229376*8^N) := by positivity
  linarith

/-- The total density: `Σ_{m≥0} 2^-(18+3m) = 1/229376`. -/
theorem total_density : ∑' m : ℕ, (1/2:ℝ)^(18+3*m) = 1/229376 := by
  have e : (fun m : ℕ => (1/2:ℝ)^(18+3*m)) = fun m => (1/2:ℝ)^18 * (1/8)^m := by
    funext m; rw [pow_add, pow_mul]; norm_num
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Census ratios: share at `k = 22` below `1/250`; growth from `k = 21` to `k = 22` above `29`. -/
theorem ratio_k22 : (2870:ℚ)/719486 < 1/250 := by norm_num
theorem ratio_k21_k22 : (29:ℚ) < 83580/2870 := by norm_num

/-- The same ratios for any census with those counts (the counts are explicit inputs). -/
theorem census_ratios {a b c : ℕ} (ha : a = 2870) (hb : b = 719486) (hc : c = 83580) :
    (a:ℚ)/b < 1/250 ∧ (29:ℚ) < c/a := by
  subst ha hb hc
  exact ⟨ratio_k22, ratio_k21_k22⟩

/-- `B = 20890`: both arms are at `2` after 115 shortcut steps. -/
theorem meet_20890 :
    shortcutStep^[115] 20890 = 2 ∧ shortcutStep^[115] (9*20890-1) = 2 := by
  constructor <;> decide +kernel

/-- `B = 3892313962`: both arms are at `29258318` after 34 shortcut steps. -/
theorem meet_3892313962 :
    shortcutStep^[34] 3892313962 = 29258318 ∧ shortcutStep^[34] (9*3892313962-1) = 29258318 := by
  constructor <;> decide +kernel

theorem merged_20890 : ∃ t, shortcutStep^[t] 20890 = shortcutStep^[t] (9*20890-1) :=
  ⟨115, by rw [meet_20890.1, meet_20890.2]⟩

theorem merged_3892313962 :
    ∃ t, shortcutStep^[t] 3892313962 = shortcutStep^[t] (9*3892313962-1) :=
  ⟨34, by rw [meet_3892313962.1, meet_3892313962.2]⟩

#print axioms geom_density
#print axioms partial_sum
#print axioms total_density
#print axioms census_ratios
#print axioms meet_20890
#print axioms meet_3892313962
end CollatzConjecture.SCoverObstructionArithmetic
