import Mathlib

/- All-candidates variable clock: bound slice.
Staged slice of lean-0ec6f94265cb, deepening VariableClockLeastCore
and VariableClockUniformCore. Concrete candidate instantiation,
uniform clock over all candidates, and callback identification are
NOT established here. This file proves: a hit within a bound gives a
least hit within that bound; two candidates with hits have a common
bound given by the sum of their clocks; a candidate with no hit
within its clock has every hit strictly after the clock; bounded
least hits over a finite family admit the family clock sum as a
uniform bound. Collatz is not proved; neither open step
(noDivergentOrbit, noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.VariableClockBoundCore

variable {Cand : Type} [DecidableEq Cand] {step : Cand → ℕ → ℕ}
  {val : Cand → ℕ}

/-- A hit within a bound gives existence of a hit, hence a least hit
at most that bound. -/
theorem least_hit_le_bound {c : Cand} {B : ℕ}
    (h : ∃ j ≤ B, step c j < val c) :
    ∃ m ≤ B, step c m < val c ∧ ∀ k, step c k < val c → m ≤ k := by
  obtain ⟨j, hj, hlt⟩ := h
  have h' : ∃ k, step c k < val c := ⟨j, hlt⟩
  refine ⟨Nat.find h', (Nat.find_min' h' hlt).trans hj, Nat.find_spec h',
    fun k hk => Nat.find_min' h' hk⟩

/-- Two candidates with hits within their clocks have hits within the
sum of the two clocks. -/
theorem pair_common_bound {c d : Cand} {clock : Cand → ℕ}
    (hc : ∃ j ≤ clock c, step c j < val c)
    (hd : ∃ j ≤ clock d, step d j < val d) :
    (∃ j ≤ clock c + clock d, step c j < val c) ∧
      ∃ j ≤ clock c + clock d, step d j < val d := by
  obtain ⟨j, hj, hlt⟩ := hc
  obtain ⟨k, hk, hlt'⟩ := hd
  exact ⟨⟨j, by omega, hlt⟩, ⟨k, by omega, hlt'⟩⟩

/-- No hit within the clock: every hit is strictly after the clock. -/
theorem hit_after_clock {c : Cand} {B j : ℕ}
    (h : ∀ k ≤ B, ¬ step c k < val c) (hj : step c j < val c) :
    B < j := by
  by_contra hle
  push_neg at hle
  exact h j hle hj

/-- Finite family: if every candidate has a hit within its own
clock, every candidate has a hit within the family clock sum. -/
theorem family_uniform_bound {clock : Cand → ℕ} {cands : Finset Cand}
    (h : ∀ c ∈ cands, ∃ j ≤ clock c, step c j < val c) :
    ∀ c ∈ cands, ∃ j ≤ ∑ i ∈ cands, clock i, step c j < val c := by
  intro c hc
  obtain ⟨j, hj, hlt⟩ := h c hc
  have hle : clock c ≤ ∑ i ∈ cands, clock i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) hc
  exact ⟨j, hj.trans hle, hlt⟩

/-- Clock sum is monotone in the family. -/
theorem clock_sum_mono {clock : Cand → ℕ} {s t : Finset Cand}
    (h : s ⊆ t) :
    ∑ i ∈ s, clock i ≤ ∑ i ∈ t, clock i :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => Nat.zero_le _)

end CollatzConjecture.VariableClockBoundCore
