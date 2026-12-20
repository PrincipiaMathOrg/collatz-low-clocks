import Mathlib

namespace CollatzConjecture.OrbitRelationBaseTransducers

-- Base transducer identities (Theorem C base case, n-cf7d0f2280).
-- Pure rational algebra; no orbit-relation or K-chart claim is made here.

def fa (t : ℚ) : ℚ := (8 * t - 5) / 9

def fb (t : ℚ) : ℚ := (8 * t - 7) / 9

def f (e : ℕ) (z : ℚ) : ℚ := (2 ^ e * z - 1) / 3

theorem base_transducer_identities (t : ℚ) :
    (3 * fa t + 2 = f 1 (4 * t + 1))
    ∧ (3 * fb t + 2 = f 3 t)
    ∧ (4 * fa t + 1 = f 3 (f 2 t))
    ∧ (4 * fb t + 1 = f 4 (f 1 t))
    ∧ (3 * fa t + 8 / 3 = f 2 (f 1 (3 * t + 2)))
    ∧ (3 * fb t + 8 / 3 = f 1 (4 * t + 1))
    ∧ (9 * fa t + 112 / 9 = f 1 (12 * t + 35 / 3))
    ∧ (9 * fb t + 112 / 9 = f 2 (6 * t + 13 / 3))
    ∧ (12 * fa t + 35 / 3 = f 4 (f 1 (3 * t + 2)))
    ∧ (12 * fb t + 35 / 3 = f 3 (4 * t + 1))
    ∧ (6 * fa t + 13 / 3 = f 2 (4 * t + 1))
    ∧ (6 * fb t + 13 / 3 = f 4 t) := by
  unfold fa fb f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end CollatzConjecture.OrbitRelationBaseTransducers
