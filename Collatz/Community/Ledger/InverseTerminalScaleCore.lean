import Collatz.Community.Ledger.InverseTerminalOwnerCore

/- Two inverse terminal tables and exact first
   positive tariff scales (lean-673e4519e41b),
   second staged slice. Owner/root table arithmetic
   and the abstract first-positive-scale minimum.
   NOT established here: 4865-node inverse graph
   completeness, that the listed roots are all raw
   Used roots, selected physical owners, or the
   Protected scales themselves. Collatz not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.InverseTerminalScaleCore

/-- First terminal table arithmetic: c = 28306,
    roots (87,0) and (1987,0) are distinct, differ
    by 1900 in the first coordinate, and the owner
    15922 satisfies 16 * 15922 = 9 * 28306 - 2,
    so owner/c is just below 9/16. -/
theorem first_terminal_table :
    (87 : ℕ) ≠ 1987 ∧ 1987 - 87 = 1900 ∧
      16 * 15922 = 9 * 28306 - 2 ∧
      15922 < 28306 ∧
      (15922 : ℚ) / 28306 < 9 / 16 := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- Second terminal table arithmetic: c = 256978,
    single root (1958,1), owner 1156402 exceeds c,
    and the two owners/terminals are ordered the
    same way: 28306 < 256978 and 15922 < 1156402. -/
theorem second_terminal_table :
    (1958 : ℕ) ≠ 87 ∧ 1958 ≠ 1987 ∧
      256978 < 1156402 ∧
      28306 < 256978 ∧ 15922 < 1156402 ∧
      1156402 - 15922 = 1140480 := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Accepted-pair count: two roots at the first
    terminal and one at the second give three
    accepted (node,u) pairs in total, matching the
    tiny finite inverse checker input size. Whether
    these are ALL such pairs is NOT proved here. -/
theorem accepted_pair_count :
    2 + 1 = 3 ∧ (3 : ℕ) < 4865 ∧ 4865 < 942557 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- First-positive-scale minimum interface: if two
    positive scales s₁ < s₂ are the exact first
    positive scales individually, the joint first
    positive scale is s₁; symmetrically for s₂ < s₁.
    That the Protected scales take specific values
    is NOT proved here. -/
theorem joint_first_scale {s₁ s₂ : ℕ}
    (h : s₁ < s₂) : min s₁ s₂ = s₁ ∧
      ∀ t : ℕ, t = s₁ ∨ t = s₂ → min s₁ s₂ ≤ t := by
  refine ⟨min_eq_left (le_of_lt h), ?_⟩
  intro t ht
  rcases ht with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem joint_first_scale' {s₁ s₂ : ℕ}
    (h : s₂ < s₁) : min s₁ s₂ = s₂ := by
  exact min_eq_right (le_of_lt h)

/-- Composition interface: table arithmetic plus
    graph completeness and Protected identification
    giving exact scales, as caller hypotheses.
    The identification is NOT proved here. -/
theorem scale_package {table graph scales : Prop}
    (ht : table) (hg : table → graph)
    (hs : graph → scales) : scales :=
  hs (hg ht)

end CollatzConjecture.InverseTerminalScaleCore
