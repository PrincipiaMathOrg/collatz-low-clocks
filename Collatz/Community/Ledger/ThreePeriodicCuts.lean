import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace CollatzConjecture.ThreePeriodicCuts

/-- Upper bound for the normalized logarithm of a single template's complexity. -/
noncomputable def complexity (p q : ℝ) : ℝ := q + 3 * p / 8

/-- The two normalized complexity costs at the cut ordered as `i,j,k`. -/
noncomputable def cutCost (pi qi pj qj pk qk : ℝ) : ℝ :=
  max (pk + max pj qj + (complexity pi qi + complexity pj qj - max pj qj) / 3)
      (qj + max pk qk + (complexity pi qi + complexity pk qk - max pk qk) / 3)

private theorem maximum_choice (a b : ℝ) :
    (max a b = a ∧ b ≤ a) ∨ (max a b = b ∧ a ≤ b) := by
  rcases le_total b a with h | h
  · exact Or.inl ⟨max_eq_left h, h⟩
  · exact Or.inr ⟨max_eq_right h, h⟩

set_option maxHeartbeats 2000000 in
/-- Across the three cyclic cuts, at least one normalized cost is at most
`5617 / 5832`. The two sum bounds allow unused mass in the gaps. -/
theorem normalized_three_cut_bound (p q : Fin 3 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp_sum : p 0 + p 1 + p 2 ≤ 1) (hq_sum : q 0 + q 1 + q 2 ≤ 1)
    (h_ratio : ∀ i, 5 * p i / 8 ≤ q i) :
    min (cutCost (p 0) (q 0) (p 1) (q 1) (p 2) (q 2))
        (min (cutCost (p 1) (q 1) (p 2) (q 2) (p 0) (q 0))
             (cutCost (p 2) (q 2) (p 0) (q 0) (p 1) (q 1))) ≤ 5617 / 5832 := by
  apply le_of_not_gt
  intro h
  obtain ⟨h0, h12⟩ := lt_min_iff.mp h
  obtain ⟨h1, h2⟩ := lt_min_iff.mp h12
  -- Choose which coordinate gives each template maximum, keeping its order inequality.
  rcases maximum_choice (p 0) (q 0) with ⟨w0, d0⟩ | ⟨w0, d0⟩ <;>
    rcases maximum_choice (p 1) (q 1) with ⟨w1, d1⟩ | ⟨w1, d1⟩ <;>
    rcases maximum_choice (p 2) (q 2) with ⟨w2, d2⟩ | ⟨w2, d2⟩
  all_goals
    simp only [cutCost, complexity, w0, w1, w2, lt_max_iff] at h0 h1 h2
    -- A strict failure at all cuts supplies one strict linear inequality at each.
    rcases h0 with c0 | c0 <;> rcases h1 with c1 | c1 <;> rcases h2 with c2 | c2 <;>
      linarith only [hp 0, hp 1, hp 2, hq 0, hq 1, hq 2, hp_sum, hq_sum,
                     h_ratio 0, h_ratio 1, h_ratio 2, d0, d1, d2, c0, c1, c2]

end CollatzConjecture.ThreePeriodicCuts

#print axioms CollatzConjecture.ThreePeriodicCuts.normalized_three_cut_bound
