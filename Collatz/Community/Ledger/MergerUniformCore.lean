import Mathlib

/- Remaining mergers variable clock: uniform-clock slice.
Third staged slice of lean-47b2d242d82f, deepening
RemainingMergerCore and MergerClockSumCore. Concrete
MixedShortcutCandidate merger beyond the bounded visitor and
remaining_mergers discharge are NOT established here. This file
proves: a finite family where every candidate meets smaller within
its own clock has a uniform clock (the sum) by which every candidate
meets smaller; the least witness time is at most any witness time;
chained drops of length three; and a candidate whose clock exceeds
the visitor bound still meets within its own clock form. Collatz is
not proved; neither open step (noDivergentOrbit,
noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.MergerUniformCore

variable {Cand : Type} [DecidableEq Cand]

/-- Uniform clock: if every candidate in a finite family meets
smaller within its own clock, then every candidate meets smaller
within the family clock sum. -/
theorem uniform_clock {step : Cand → ℕ → ℕ} {val clock : Cand → ℕ}
    {cands : Finset Cand}
    (h : ∀ c ∈ cands, ∃ j ≤ clock c, step c j < val c) :
    ∀ c ∈ cands, ∃ j ≤ ∑ i ∈ cands, clock i, step c j < val c := by
  intro c hc
  obtain ⟨j, hj, hlt⟩ := h c hc
  have hle : clock c ≤ ∑ i ∈ cands, clock i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) hc
  exact ⟨j, hj.trans hle, hlt⟩

/-- The least witness time is at most any given witness time. -/
theorem least_witness_le {step : Cand → ℕ → ℕ} {val : Cand → ℕ}
    {c : Cand} {j : ℕ} (hj : step c j < val c) :
    Nat.find (⟨j, hj⟩ : ∃ k, step c k < val c) ≤ j :=
  Nat.find_min' _ hj

/-- Chained drops of length three: a < b < c < d gives a + 3 ≤ d. -/
theorem chain_drop_three {a b c d : ℕ}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    a + 3 ≤ d ∧ a ≠ d := by omega

/-- Beyond-bound form: a witness at time j with bound < j ≤ clock
meets smaller beyond the bounded visitor range but within clock. -/
theorem beyond_bound_witness {step : Cand → ℕ → ℕ} {val clock : Cand → ℕ}
    {c : Cand} {bound j : ℕ}
    (hj : step c j < val c) (hbound : bound < j) (hclock : j ≤ clock c) :
    ∃ k, bound < k ∧ k ≤ clock c ∧ step c k < val c :=
  ⟨j, hbound, hclock, hj⟩

/-- Clock sum of a singleton family is the candidate's own clock. -/
theorem clock_sum_singleton {clock : Cand → ℕ} {c : Cand} :
    ∑ i ∈ ({c} : Finset Cand), clock i = clock c := by simp

/-- Adding a candidate to the family does not decrease the family
clock sum. -/
theorem clock_sum_mono_insert {clock : Cand → ℕ} {cands : Finset Cand}
    {c : Cand} :
    ∑ i ∈ cands, clock i ≤ ∑ i ∈ insert c cands, clock i := by
  by_cases hc : c ∈ cands
  · rw [Finset.insert_eq_of_mem hc]
  · rw [Finset.sum_insert hc]
    omega

end CollatzConjecture.MergerUniformCore
