import Mathlib
import Collatz.Community.Ledger.BjDefinitions

namespace BjTail

open BjDefinitions Classical

/-- Tail contribution: pairs with root `m > R` (all eligible `e`). -/
noncomputable def tailB (j R : ℕ) : ℕ :=
  ∑ x ∈ Finset.filter (fun x => R < x.1) (pairs j), U j x.1 x.2 * V j x.1 x.2

/-- Fixed-root contribution: pairs with root `m ≤ R`. -/
noncomputable def fixedB (j R : ℕ) : ℕ :=
  ∑ x ∈ Finset.filter (fun x => ¬ R < x.1) (pairs j), U j x.1 x.2 * V j x.1 x.2

/-- `B_j` splits into fixed-root and tail contributions. -/
theorem B_eq_fixed_add_tail (j R : ℕ) : B j = fixedB j R + tailB j R := by
  unfold B fixedB tailB
  rw [← Finset.sum_filter_add_sum_filter_not (pairs j) (fun x => R < x.1)
    (fun x => U j x.1 x.2 * V j x.1 x.2)]
  ring

/-- Tail bound (T), limsup form, uniform in `e` since the tail sum ranges
over all eligible exponents: for every `ε > 0` there is a cutoff `R` and a
scale `J` beyond which the tail is at most `ε * 4^j`. -/
def TailBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R J : ℕ, ∀ j : ℕ, J ≤ j → (tailB j R : ℝ) ≤ ε * 4 ^ j

/-- Conditional assembly: tail bound plus eventual fixed-root smallness at
every cutoff gives `B_j = o(4^j)` in eventual epsilon form. -/
theorem B_small_of_tail_and_fixed (hT : TailBound)
    (hF : ∀ R : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, ∀ j : ℕ, J ≤ j → (fixedB j R : ℝ) ≤ ε * 4 ^ j) :
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j → (B j : ℝ) ≤ ε * 4 ^ j := by
  intro ε hε
  obtain ⟨R, J₁, htail⟩ := hT (ε / 2) (by linarith)
  obtain ⟨J₂, hfixed⟩ := hF R (ε / 2) (by linarith)
  refine ⟨max J₁ J₂, fun j hj => ?_⟩
  have h1 := htail j (le_trans (le_max_left _ _) hj)
  have h2 := hfixed j (le_trans (le_max_right _ _) hj)
  have hsplit : (B j : ℝ) = fixedB j R + tailB j R := by
    exact_mod_cast B_eq_fixed_add_tail j R
  rw [hsplit]
  linarith

end BjTail
