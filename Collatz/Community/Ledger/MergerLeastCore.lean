import Mathlib

/- Remaining mergers variable clock: least-clock slice.
Fourth staged slice of lean-47b2d242d82f, deepening
RemainingMergerCore, MergerClockSumCore and MergerUniformCore.
Concrete MixedShortcutCandidate merger beyond the bounded visitor and
remaining_mergers discharge are NOT established here. This file
proves: the least witness time itself is a witness; no witness exists
strictly before the least witness time; a uniform bound for a family
bounds every least witness time; chained drops of length four; the
clock sum over a pair is the sum of the two clocks. Collatz is not
proved; neither open step (noDivergentOrbit, noNontrivialCycle) is
discharged. -/

namespace CollatzConjecture.MergerLeastCore

variable {Cand : Type} [DecidableEq Cand]

/-- The least witness time is itself a witness. -/
theorem least_witness_spec {step : Cand → ℕ → ℕ} {val : Cand → ℕ}
    {c : Cand} (h : ∃ k, step c k < val c) :
    step c (Nat.find h) < val c :=
  Nat.find_spec h

/-- No witness exists strictly before the least witness time. -/
theorem no_witness_before_least {step : Cand → ℕ → ℕ} {val : Cand → ℕ}
    {c : Cand} (h : ∃ k, step c k < val c) {j : ℕ}
    (hj : j < Nat.find h) :
    ¬ step c j < val c :=
  Nat.find_min h hj

/-- A uniform clock bound for a family bounds the least witness time
of every candidate whose least witness is within its own clock. -/
theorem least_le_uniform {step : Cand → ℕ → ℕ} {val clock : Cand → ℕ}
    {cands : Finset Cand} {c : Cand} (hc : c ∈ cands)
    (h' : ∃ k, step c k < val c) (hclock : Nat.find h' ≤ clock c) :
    Nat.find h' ≤ ∑ i ∈ cands, clock i := by
  have hle : clock c ≤ ∑ i ∈ cands, clock i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) hc
  exact hclock.trans hle

/-- Chained drops of length four: a < b < c < d < e gives a + 4 ≤ e. -/
theorem chain_drop_four {a b c d e : ℕ}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) :
    a + 4 ≤ e ∧ a ≠ e := by omega

/-- Clock sum over a pair of distinct candidates. -/
theorem clock_sum_pair {clock : Cand → ℕ} {c d : Cand} (h : c ≠ d) :
    ∑ i ∈ ({c, d} : Finset Cand), clock i = clock c + clock d := by
  rw [Finset.sum_pair h]

/-- If every candidate clock is at most B, the family clock sum is at
most the family size times B. -/
theorem clock_sum_le_card_mul {clock : Cand → ℕ} {cands : Finset Cand}
    {B : ℕ} (h : ∀ c ∈ cands, clock c ≤ B) :
    ∑ i ∈ cands, clock i ≤ cands.card * B := by
  calc ∑ i ∈ cands, clock i ≤ ∑ _i ∈ cands, B :=
        Finset.sum_le_sum h
    _ = cands.card * B := by
        rw [Finset.sum_const, smul_eq_mul]

end CollatzConjecture.MergerLeastCore
