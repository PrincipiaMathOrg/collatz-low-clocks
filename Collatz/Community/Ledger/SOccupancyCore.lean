import Mathlib

/- S occupancy: abstract core slice.
Staged slice of lean-1b90a65bc08a (S occupancy theorem + ternary
S-infiniteness). The concrete sparse set S, ternary cylinders,
forced parity prefixes and StepOnS identification are NOT established
here. This file proves the abstract facts the occupancy argument
needs: a noncontracting prefix with positive length has a positive
odd count and ratio at least one; an infinite set of naturals is
unbounded above; removing a finite catalogue from an infinite set
leaves it infinite; and a finite catalogue whose union is not the
whole finite ambient set leaves a nonempty complement. Collatz is
not proved; neither open step (noDivergentOrbit,
noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.SOccupancyCore

/-- Noncontracting prefix: 2^i ≤ 3^odds with i positive forces
odds positive. -/
theorem odds_pos_of_noncontracting {i odds : ℕ}
    (h : 2 ^ i ≤ 3 ^ odds) (hi : 0 < i) : 0 < odds := by
  by_contra h0
  push_neg at h0
  interval_cases odds
  simp at h
  have : 1 < 2 ^ i := Nat.one_lt_two_pow_iff.mpr (by omega)
  omega

/-- Noncontracting ratio is at least one. -/
theorem ratio_ge_one_of_noncontracting {i odds : ℕ}
    (h : 2 ^ i ≤ 3 ^ odds) :
    (1 : ℝ) ≤ (3 : ℝ) ^ odds / 2 ^ i := by
  rw [le_div_iff₀ (by positivity)]
  have h' : ((2 ^ i : ℕ) : ℝ) ≤ ((3 ^ odds : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- An infinite set of naturals is unbounded above: it contains
arbitrarily large elements. -/
theorem unbounded_of_infinite {S : Set ℕ} (hS : S.Infinite) (N : ℕ) :
    ∃ x ∈ S, N < x := by
  by_contra h
  push_neg at h
  apply hS
  apply Set.Finite.subset (Set.finite_Iic N)
  intro x hx
  exact h x hx

/-- Removing a finite catalogue from an infinite set leaves an
infinite set. -/
theorem infinite_diff_finite {S : Set ℕ} {C : Finset ℕ}
    (hS : S.Infinite) : (S \ ↑C).Infinite :=
  hS.diff C.finite_toSet

/-- A finite catalogue whose union is not everything leaves a
nonempty complement in the ambient finset. -/
theorem complement_nonempty_of_union_ne {α : Type*} [DecidableEq α]
    {U : Finset α} {F : Finset (Finset α)}
    (h : F.biUnion id ≠ U) (hsub : F.biUnion id ⊆ U) :
    (U \ F.biUnion id).Nonempty := by
  obtain ⟨x, hxU, hxF⟩ :=
    Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, h⟩)
  exact ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxF⟩⟩

/-- Complement share is positive when the catalogue union is a
proper subset of the ambient set. -/
theorem complement_share_pos {α : Type*} [DecidableEq α]
    {U : Finset α} {F : Finset (Finset α)}
    (h : F.biUnion id ⊂ U) :
    0 < ((U \ F.biUnion id).card : ℝ) / U.card := by
  obtain ⟨x, hxU, hxF⟩ := Finset.exists_of_ssubset h
  apply div_pos
  · exact_mod_cast Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxF⟩⟩
  · exact_mod_cast Finset.card_pos.mpr ⟨x, hxU⟩

end CollatzConjecture.SOccupancyCore
