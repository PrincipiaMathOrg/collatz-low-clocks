import Mathlib

-- [lean-e] b4 determines (b0, word4)? Abstract refutation + G<=5 boundary.
-- Transition convention explicit: 2^g_i * b_i = 3 * b_{i-1} + 1, b_i odd,
-- g_i >= 1. Census/window bijection NOT claimed. Collatz not proved.

namespace CollatzConjecture.B4Injectivity

def Traj4 (b0 b1 b2 b3 b4 g1 g2 g3 g4 : ℕ) : Prop :=
  Odd b0 ∧ Odd b1 ∧ Odd b2 ∧ Odd b3 ∧ Odd b4
    ∧ 1 ≤ g1 ∧ 1 ≤ g2 ∧ 1 ≤ g3 ∧ 1 ≤ g4
    ∧ 2 ^ g1 * b1 = 3 * b0 + 1
    ∧ 2 ^ g2 * b2 = 3 * b1 + 1
    ∧ 2 ^ g3 * b3 = 3 * b2 + 1
    ∧ 2 ^ g4 * b4 = 3 * b3 + 1

-- Slot identity: 2^G * b4 = 81 * b0 + C(g1,g2,g3).
theorem slot_identity {b0 b1 b2 b3 b4 g1 g2 g3 g4 : ℕ}
    (h : Traj4 b0 b1 b2 b3 b4 g1 g2 g3 g4) :
    2 ^ (g1 + g2 + g3 + g4) * b4
      = 81 * b0 + (27 + 9 * 2 ^ g1 + 3 * 2 ^ (g1 + g2) + 2 ^ (g1 + g2 + g3)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, h3, h4⟩ := h
  rw [pow_add, pow_add, pow_add]
  linear_combination 27 * h1 + 9 * 2 ^ g1 * h2
    + 3 * (2 ^ g1 * 2 ^ g2) * h3 + (2 ^ g1 * 2 ^ g2 * 2 ^ g3) * h4

-- Refutation: b4 = 5 arises from (b0, word) = (7, (1,1,2,3)) and
-- (15, (1,1,1,5)). So b4 alone does not determine (b0, word4) abstractly.
theorem b4_not_determine :
    ∃ b0 b1 b2 b3 g1 g2 g3 g4 b0' b1' b2' b3' g1' g2' g3' g4',
      Traj4 b0 b1 b2 b3 5 g1 g2 g3 g4
        ∧ Traj4 b0' b1' b2' b3' 5 g1' g2' g3' g4'
        ∧ b0 ≠ b0' ∧ (g1, g2, g3, g4) ≠ (g1', g2', g3', g4') := by
  refine ⟨7, 11, 17, 13, 1, 1, 2, 3, 15, 23, 35, 53, 1, 1, 1, 5, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Traj4]

-- Boundary: with the extra hypothesis G = g1+g2+g3+g4 ≤ 5 on both
-- trajectories, b4 does determine b0 and the word. The five words are
-- (1,1,1,1) and the four with a single 2; slot identity + b0 odd separates
-- all 25 pairs. Sharp in G: collision (27,(1,2,1,1)) vs (55,(1,1,3,1))
-- at b4 = 71 has G = 5 vs 6.
theorem eq_of_G_le_five {b0 b1 b2 b3 b4 g1 g2 g3 g4
    b0' b1' b2' b3' g1' g2' g3' g4' : ℕ}
    (h : Traj4 b0 b1 b2 b3 b4 g1 g2 g3 g4)
    (h' : Traj4 b0' b1' b2' b3' b4 g1' g2' g3' g4')
    (hG : g1 + g2 + g3 + g4 ≤ 5) (hG' : g1' + g2' + g3' + g4' ≤ 5) :
    b0 = b0' ∧ g1 = g1' ∧ g2 = g2' ∧ g3 = g3' ∧ g4 = g4' := by
  have hs := slot_identity h
  have hs' := slot_identity h'
  obtain ⟨⟨k, hk⟩, -, -, -, -, hg1, hg2, hg3, hg4, -, -, -, -⟩ := h
  obtain ⟨⟨k', hk'⟩, -, -, -, -, hg1', hg2', hg3', hg4', -, -, -, -⟩ := h'
  have hw : (g1 = 1 ∧ g2 = 1 ∧ g3 = 1 ∧ g4 = 1)
      ∨ (g1 = 1 ∧ g2 = 1 ∧ g3 = 1 ∧ g4 = 2)
      ∨ (g1 = 1 ∧ g2 = 1 ∧ g3 = 2 ∧ g4 = 1)
      ∨ (g1 = 1 ∧ g2 = 2 ∧ g3 = 1 ∧ g4 = 1)
      ∨ (g1 = 2 ∧ g2 = 1 ∧ g3 = 1 ∧ g4 = 1) := by omega
  have hw' : (g1' = 1 ∧ g2' = 1 ∧ g3' = 1 ∧ g4' = 1)
      ∨ (g1' = 1 ∧ g2' = 1 ∧ g3' = 1 ∧ g4' = 2)
      ∨ (g1' = 1 ∧ g2' = 1 ∧ g3' = 2 ∧ g4' = 1)
      ∨ (g1' = 1 ∧ g2' = 2 ∧ g3' = 1 ∧ g4' = 1)
      ∨ (g1' = 2 ∧ g2' = 1 ∧ g3' = 1 ∧ g4' = 1) := by omega
  rcases hw with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hw' with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    omega

end CollatzConjecture.B4Injectivity
