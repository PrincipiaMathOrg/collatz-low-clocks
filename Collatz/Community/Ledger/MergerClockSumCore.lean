import Mathlib

/- Remaining mergers variable clock: clock-sum/least-witness slice.
Second staged slice of lean-47b2d242d82f, deepening
RemainingMergerCore. Concrete MixedShortcutCandidate merger beyond
the bounded visitor and remaining_mergers discharge are NOT
established here. This file proves: a least smaller-witness time
exists and is minimal; every finite family has a uniform clock given
by the sum of per-candidate clocks (each clock at most the sum);
witness drop is at least one; chained smaller values strictly
decrease and cannot return. Collatz is not proved; neither open step
is discharged. -/

namespace CollatzConjecture.MergerClockSumCore

variable {Cand : Type}

/-- Least witness: if some step meets smaller, the least such time
meets smaller and no earlier time does. -/
theorem least_witness {step : Cand → ℕ → ℕ} {val : Cand → ℕ} {c : Cand}
    (h : ∃ j, step c j < val c) :
    step c (Nat.find h) < val c ∧
      ∀ j < Nat.find h, ¬ step c j < val c :=
  ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩

/-- Each per-candidate clock is at most the family clock sum. -/
theorem clock_le_sum {clock : Cand → ℕ} {cands : Finset Cand} {c : Cand}
    (hc : c ∈ cands) : clock c ≤ ∑ i ∈ cands, clock i :=
  Finset.single_le_sum (fun i _ => Nat.zero_le _) hc

/-- Uniform clock from the sum: a witness within the candidate's own
clock is a witness within the family clock sum. -/
theorem meets_within_sum {step : Cand → ℕ → ℕ} {val clock : Cand → ℕ}
    {cands : Finset Cand} {c : Cand} (hc : c ∈ cands)
    (h : ∃ j ≤ clock c, step c j < val c) :
    ∃ j ≤ ∑ i ∈ cands, clock i, step c j < val c := by
  obtain ⟨j, hj, hlt⟩ := h
  exact ⟨j, hj.trans (clock_le_sum hc), hlt⟩

/-- Witness drop is at least one. -/
theorem drop_at_least_one {step : Cand → ℕ → ℕ} {val : Cand → ℕ}
    {c : Cand} {j : ℕ} (h : step c j < val c) :
    step c j + 1 ≤ val c := h

/-- Chained smaller values strictly decrease: a < b and b < c give
a + 2 ≤ c, so a merger chain cannot return to its start value. -/
theorem chain_drop_two {a b c : ℕ} (h1 : a < b) (h2 : b < c) :
    a + 2 ≤ c ∧ a ≠ c := by omega

/-- Clock budget split: bounded visitors plus beyond-bound candidates
count to the family total (hypothesis form). -/
theorem visitor_split_count {bounded beyond total : ℕ}
    (h : bounded + beyond = total) :
    bounded ≤ total ∧ beyond ≤ total := by omega

/-- Variable clock dominates any fixed bound eventually in the stated
form: clock c = bound + d gives bound ≤ clock c. -/
theorem clock_ge_bound {clock : Cand → ℕ} {c : Cand} {bound d : ℕ}
    (h : clock c = bound + d) : bound ≤ clock c := by omega

end CollatzConjecture.MergerClockSumCore
