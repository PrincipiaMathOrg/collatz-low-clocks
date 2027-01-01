import Collatz.Community.Ledger.PairChainIdentification

/-!
# `(e,M)` chain equivalence for Shield both-contact

Interface file for findings note n-cf7bd9b312, assembling landed
`PairChainIdentification` and `AbstractMDPSoundness`: contact
(merge) iff `(e,M) = (0,0)`, initials lower `(2,-1)`, upper
`(-2,413)`, and the `(e,M,p)` transition cases.
-/

namespace CollatzConjecture.EMChainEquivalence

open CollatzConjecture.AbstractMDPSoundness
open CollatzConjecture.PairChainIdentification

/-- Contact iff `(e,M) = (0,0)`. -/
theorem contact_iff (x y op oq : ℤ) :
    Merged x y op oq 4 ↔
      pairE op oq 4 = 0 ∧ pairM x y (pairE op oq 4) = 0 :=
  merged_iff x y op oq 4

/-- Initial states lower `(2,-1)`, upper `(-2,413)`. -/
theorem initials :
    (pairE 1 7 (6 - 2) = 2 ∧ pairM 10 91 (pairE 1 7 (6 - 2)) = -1) ∧
    (pairE 6 8 (8 - 4) = -2 ∧
      pairM 21734 2369 (pairE 6 8 (8 - 4)) = 413) :=
  ⟨initial_lower, initial_upper⟩

/-- Transition cases: `M` even keeps `e`; `M` odd moves `e`
by `-1` if `p=1`, `+1` if `p=0`. -/
theorem transition_e {e M : ℤ} (p : ℕ) :
    (M % 2 = 0 → stepE e M p = e) ∧
    (M % 2 ≠ 0 → stepE e M 1 = e - 1) ∧
    (M % 2 ≠ 0 → stepE e M 0 = e + 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    unfold stepE
  · rw [if_pos h]
  · rw [if_neg h, if_pos rfl]
  · rw [if_neg h, if_neg (by norm_num : ¬(0 : ℕ) = 1)]

/-- `(0,0)` absorbing. -/
theorem absorbing_zero (p : ℕ) (hp : p = 0 ∨ p = 1) :
    stepE 0 0 p = 0 ∧ stepM 0 0 p = 0 :=
  absorbing p hp

end CollatzConjecture.EMChainEquivalence
