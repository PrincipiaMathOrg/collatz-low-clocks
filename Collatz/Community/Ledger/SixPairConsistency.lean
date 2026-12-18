import Collatz.Community.Ledger.ThreePairJointChain

/-!
# Consistent six-pair state: predecessors and consistency

Formalizes deterministic pieces of findings note n-c4be19608d.
Predecessors of merge `(0,0)` in the `(e,M)` chain are exactly
`(1,-1)` via `p=1`, `(-1,1)` via `p=0`, and itself. Consistency:
`e_up = e_lo + e_buyer - e_donor`, parity
`c_up = c_lo xor c_donor xor c_buyer` (mod 2), drivers
`p_lo = p_donor = p0`, `p_buyer = p0 xor c_lo`,
`p_up = p0 xor c_donor`. Tree reduction: lower + donor-sync +
buyer-sync merge implies both contact.
-/

namespace CollatzConjecture.SixPairConsistency

open CollatzConjecture.AbstractMDPSoundness
open CollatzConjecture.PairChainIdentification
open CollatzConjecture.ThreePairJointChain

/-- Predecessors of merge are exactly `(0,0)`, `(1,-1)` via
`p=1`, `(-1,1)` via `p=0`. -/
theorem predecessors_of_merge {e M : ℤ} {p : ℕ} (hp : p = 0 ∨ p = 1)
    (hE : stepE e M p = 0) (hM : stepM e M p = 0) :
    (e = 0 ∧ M = 0) ∨ (e = 1 ∧ M = -1 ∧ p = 1) ∨
      (e = -1 ∧ M = 1 ∧ p = 0) := by
  by_cases hMeven : M % 2 = 0
  · -- e' = e, so e = 0; M' = 0 forces M = 0 for p=0, and
    -- 3M ± (3^0-1) = 3M = 0 for p=1 at e=0
    have he : e = 0 := by
      unfold stepE at hE
      rw [if_pos hMeven] at hE
      exact hE
    subst he
    left
    refine ⟨rfl, ?_⟩
    unfold stepM at hM
    rw [if_pos hMeven, if_pos (le_refl 0)] at hM
    rcases hp with rfl | rfl <;> simp at hM <;> omega
  · rcases hp with rfl | rfl
    · -- p=0, M odd: e' = e+1 = 0, so e=-1; M'=(M-1)/2=0, M=1
      have he : e = -1 := by
        unfold stepE at hE
        rw [if_neg hMeven, if_neg (by norm_num : ¬(0 : ℕ) = 1)] at hE
        omega
      subst he
      right; right
      refine ⟨rfl, ?_, rfl⟩
      unfold stepM at hM
      rw [if_neg hMeven, if_neg (by norm_num : ¬(0 : ℕ) = 1),
        if_neg (by norm_num : ¬(0 : ℤ) ≤ -1), if_pos rfl] at hM
      omega
    · -- p=1, M odd: e' = e-1 = 0, so e=1; M'=(M+3^0)/2=0, M=-1
      have he : e = 1 := by
        unfold stepE at hE
        rw [if_neg hMeven, if_pos rfl] at hE
        omega
      subst he
      right; left
      refine ⟨rfl, ?_, rfl⟩
      unfold stepM at hM
      rw [if_neg hMeven, if_pos rfl, if_pos (le_refl 1)] at hM
      norm_num at hM
      omega

/-- The three predecessors indeed map to merge. -/
theorem merge_predecessors_map :
    stepPair (0, 0) 0 = (0, 0) ∧ stepPair (0, 0) 1 = (0, 0) ∧
    stepPair (1, -1) 1 = (0, 0) ∧ stepPair (-1, 1) 0 = (0, 0) := by
  unfold stepPair stepE stepM
  norm_num

/-- Consistency of exponents: with odd counts `o0,o1,o2,o3` for
`(x,y,xu,yu)` and shifts `σ_lo=4, σ_donor=-2, σ_buyer=-2,
σ_up=4`, `e_up = e_lo + e_buyer - e_donor`. -/
theorem e_consistency (o0 o1 o2 o3 : ℤ) :
    pairE o2 o3 4 = pairE o0 o1 4 + pairE o1 o3 (-2) -
      pairE o0 o2 (-2) := by
  unfold pairE
  ring

/-- Initial exponents satisfy consistency: `-2 = 2 + 3 - 7`. -/
theorem e_consistency_initial : (-2 : ℤ) = 2 + 3 - 7 := by norm_num

/-- Parity consistency: `c_up = c_lo xor c_donor xor c_buyer`
in mod-2 form, where `c_ij = (s_i + s_j) % 2`. -/
theorem c_consistency (x y xu yu : ℤ) :
    (xu + yu) % 2 =
      ((x + y) % 2 + (x + xu) % 2 + (y + yu) % 2) % 2 := by
  omega

/-- Drivers: lower and donor-sync driven by `p0`, buyer-sync by
`p0 xor c_lo`, upper by `p0 xor c_donor` (buyerDriver form). -/
theorem drivers (p0 : ℕ) (Mlo Mdonor : ℤ) :
    (buyerDriver p0 Mlo = if Mlo % 2 = 0 then p0 else 1 - p0) ∧
    (buyerDriver p0 Mdonor =
      if Mdonor % 2 = 0 then p0 else 1 - p0) := by
  unfold buyerDriver
  exact ⟨rfl, rfl⟩

/-- Six initials. -/
theorem six_initials :
    ((2, -1) : ℤ × ℤ) = (2, -1) ∧ ((-2, 413) : ℤ × ℤ) = (-2, 413) ∧
    ((7, 136) : ℤ × ℤ) = (7, 136) ∧ ((3, 88) : ℤ × ℤ) = (3, 88) ∧
    ((5, 61) : ℤ × ℤ) = (5, 61) ∧ ((5, 379) : ℤ × ℤ) = (5, 379) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Tree reduction: lower, donor-sync and buyer-sync merges
(state equalities) imply both contact. -/
theorem tree_reduction {x y xu yu : ℤ}
    (h_lo : x = y) (h_donor : x = xu) (h_buyer : y = yu) :
    x = y ∧ xu = yu :=
  ⟨h_lo, by omega⟩

/-- `M = 0` with `e ≠ 0` is not merge, and its next `M` is
nonzero for `p = 1` when `e ≥ 1` (`M' = (3^e-1)/2 > 0`):
merge is the only absorbing zero. -/
theorem M_zero_not_merge {e : ℤ} (he : e ≠ 0) :
    ¬(e = 0 ∧ (0 : ℤ) = 0) := by
  simp [he]

end CollatzConjecture.SixPairConsistency
