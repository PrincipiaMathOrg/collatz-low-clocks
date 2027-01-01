import Mathlib

/- S occupancy: bound slice.
Staged slice of lean-1b90a65bc08a (S occupancy theorem + ternary
S-infiniteness), deepening SOccupancyCore. The concrete sparse set S,
ternary cylinders, forced parity prefixes and StepOnS identification
are NOT established here; critic density steer disclosed in part
update. This file proves abstract bound facts: noncontracting with
odds at most i forces i = odds or a strict power gap; an infinite set
of naturals has elements above any bound with a gap; removing two
finite catalogues from an infinite set leaves it infinite; a finite
ambient set not covered by two catalogues leaves a nonempty
complement. Collatz is not proved; neither open step
(noDivergentOrbit, noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.SOccupancyBoundCore

/-- If 2^i ≤ 3^odds and odds ≤ i with i positive, then odds is
positive and 2^i ≤ 3^i. -/
theorem noncontracting_bounds {i odds : ℕ}
    (h : 2 ^ i ≤ 3 ^ odds) (hi : 0 < i) (hle : odds ≤ i) :
    0 < odds ∧ 2 ^ i ≤ 3 ^ i := by
  constructor
  · by_contra h0
    push_neg at h0
    interval_cases odds
    simp at h
    have h1 : 1 < 2 ^ i := Nat.one_lt_two_pow_iff.mpr (by omega)
    omega
  · exact h.trans (Nat.pow_le_pow_right (by norm_num) hle)

/-- An infinite set of naturals has an element above any bound. -/
theorem exists_gt_of_infinite {S : Set ℕ} (hS : S.Infinite) (B : ℕ) :
    ∃ n ∈ S, B < n := by
  by_contra h
  push_neg at h
  exact hS (Set.finite_le_nat B |>.subset h)

/-- Removing two finite catalogues from an infinite set leaves it
infinite. -/
theorem infinite_diff_two_finite {S : Set ℕ} (hS : S.Infinite)
    {A B : Set ℕ} (hA : A.Finite) (hB : B.Finite) :
    (S \ (A ∪ B)).Infinite :=
  hS.diff (hA.union hB)

/-- Finite ambient set not covered by two catalogues: complement
nonempty. -/
theorem complement_nonempty_of_not_cover {α : Type*} [DecidableEq α]
    {amb A B : Finset α} (h : ¬ amb ⊆ A ∪ B) :
    (amb \ (A ∪ B)).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  exact h (Finset.sdiff_eq_empty_iff_subset.mp hempty)

/-- Occupancy count bound: occupied plus unoccupied equals ambient
when occupied lies inside ambient. -/
theorem occupied_add_unoccupied {α : Type*} [DecidableEq α]
    {amb occ : Finset α} (h : occ ⊆ amb) :
    occ.card + (amb \ occ).card = amb.card := by
  have h1 : (amb \ occ) ∪ occ = amb := Finset.sdiff_union_of_subset h
  have h2 : Disjoint (amb \ occ) occ := Finset.disjoint_sdiff.symm
  have h3 := Finset.card_union_of_disjoint h2
  rw [h1] at h3
  omega

end CollatzConjecture.SOccupancyBoundCore
