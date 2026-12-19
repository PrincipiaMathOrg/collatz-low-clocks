import Mathlib.Tactic

/- Beta_G excess identity / run dynamics, abstract form
   (lean-5470e1c54e96).

   The part goal does not pin a landed definition of `Beta_G`, so this
   file formalizes the abstract excess/run-dynamics core with explicit
   hypotheses, in the same style as other conditional interfaces in
   the ledger.  For a rational sequence `b` and a threshold `c`, the
   excess is `e t = b t - c`.  We prove:

   * the one-step excess identity `e (t+1) = e t + (b (t+1) - b t)`;
   * the telescoping run identity
     `e n = e 0 + ∑ t in Finset.range n, (b (t+1) - b t)`;
   * the drift-transfer hitting bound: if every step taken while the
     excess is positive drops `b` by at least `δ > 0`, then the excess
     is `≤ 0` at some time `n ≤ ⌈e 0 / δ⌉₊` (stated with an explicit
     natural bound `N` satisfying `e 0 ≤ N * δ`).

   Instantiating `b` at a landed `Beta_G` orbit and verifying the
   negative-drift hypothesis there remain separate unproved work.
   No callback is discharged. -/

namespace BetaGExcessRunDynamics

open Finset

/-- Excess of a sequence over a threshold. -/
def excess (b : ℕ → ℚ) (c : ℚ) (t : ℕ) : ℚ := b t - c

/-- One-step excess identity. -/
theorem excess_succ (b : ℕ → ℚ) (c : ℚ) (t : ℕ) :
    excess b c (t + 1) = excess b c t + (b (t + 1) - b t) := by
  simp only [excess]; ring

/-- Telescoping run identity: excess after `n` steps is the initial
    excess plus the sum of the step increments. -/
theorem excess_eq_initial_add_sum (b : ℕ → ℚ) (c : ℚ) (n : ℕ) :
    excess b c n =
      excess b c 0 + ∑ t ∈ Finset.range n, (b (t + 1) - b t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, excess_succ, ih]
    ring

/-- If every step drops `b` by at least `δ`, the excess after `n`
    steps is at most `e 0 - n * δ`. -/
theorem excess_le_of_step_drop {b : ℕ → ℚ} {c δ : ℚ}
    (hstep : ∀ t, b (t + 1) - b t ≤ -δ) (n : ℕ) :
    excess b c n ≤ excess b c 0 - n * δ := by
  rw [excess_eq_initial_add_sum]
  have hsum : ∑ t ∈ Finset.range n, (b (t + 1) - b t) ≤ -(n : ℚ) * δ := by
    calc ∑ t ∈ Finset.range n, (b (t + 1) - b t)
        ≤ ∑ _t ∈ Finset.range n, (-δ) :=
          Finset.sum_le_sum fun t _ => hstep t
      _ = -(n : ℚ) * δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  linarith

/-- Drift-transfer hitting bound, conditional form: if steps taken
    while the excess is positive drop `b` by at least `δ > 0`, and
    `e 0 ≤ N * δ`, then the excess is nonpositive at some time
    `n ≤ N`.  This is the run-dynamics input a drift-transfer
    argument needs; verifying the drift hypothesis for an actual
    `Beta_G` orbit is the unproved instantiation. -/
theorem exists_excess_nonpos_of_drift {b : ℕ → ℚ} {c δ : ℚ} {N : ℕ}
    (hδ : 0 < δ)
    (hdrift : ∀ t, 0 < excess b c t → b (t + 1) - b t ≤ -δ)
    (hN : excess b c 0 ≤ N * δ) :
    ∃ n ≤ N, excess b c n ≤ 0 := by
  by_contra hcon
  push_neg at hcon
  -- Every excess up to time N is positive, so every step drops by δ.
  have hpos : ∀ t ≤ N, 0 < excess b c t := fun t ht => hcon t ht
  have hdrop : ∀ t < N, b (t + 1) - b t ≤ -δ :=
    fun t ht => hdrift t (hpos t (le_of_lt ht))
  have hle : excess b c N ≤ excess b c 0 - N * δ := by
    rw [excess_eq_initial_add_sum]
    have hsum : ∑ t ∈ Finset.range N, (b (t + 1) - b t) ≤ -(N : ℚ) * δ := by
      calc ∑ t ∈ Finset.range N, (b (t + 1) - b t)
          ≤ ∑ _t ∈ Finset.range N, (-δ) :=
            Finset.sum_le_sum fun t ht =>
              hdrop t (Finset.mem_range.mp ht)
        _ = -(N : ℚ) * δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  have := hpos N le_rfl
  linarith

/-- Contrapositive run bound: if the excess stays positive through
    time `N` under the drift hypothesis, then `N * δ < e 0`, so a
    positive-excess run has length bounded by the initial excess
    divided by the per-step drop. -/
theorem run_length_lt_of_excess_pos {b : ℕ → ℚ} {c δ : ℚ} {N : ℕ}
    (hδ : 0 < δ)
    (hdrift : ∀ t, 0 < excess b c t → b (t + 1) - b t ≤ -δ)
    (hpos : ∀ t ≤ N, 0 < excess b c t) :
    (N : ℚ) * δ < excess b c 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨n, hnN, hn⟩ := exists_excess_nonpos_of_drift hδ hdrift hcon
  exact absurd hn (not_le.mpr (hpos n hnN))

#print axioms excess_succ
#print axioms excess_eq_initial_add_sum
#print axioms excess_le_of_step_drop
#print axioms exists_excess_nonpos_of_drift
#print axioms run_length_lt_of_excess_pos

end BetaGExcessRunDynamics
