import Mathlib

/-!
# Sharp interval savings: abstract counting core

Part `lean-c8ea83f32596`.  Abstract counting core of the interval
savings statement: in an interval of `M` indices, if the failure
set (indices missing at least one of the `G+1` donor tickets) has
cardinality at most `ε·M`, then at least `(1-ε)·M` indices are
good.  Includes the union bound over tickets, the integer
rounding form, the variable-`ε(M) = B/M` form, and the regime
where no positive savings count follows (`ε ≥ 1`).

Explicit remaining, not proved here: the
`WalletLadderIntervals.uniform/early` and `period_le` inputs, the
actual original-rank portfolio, the common clock, and the row-314
callbacks toward `noDivergentOrbit` / `noNontrivialCycle`.
Collatz is not proved.
-/

namespace IntervalSavingsCore

open Finset

variable {M : ℕ} {good : ℕ → Prop} [DecidablePred good]

/-- Good and bad indices partition the interval. -/
theorem good_add_bad :
    ((Finset.range M).filter good).card +
      ((Finset.range M).filter (fun i => ¬ good i)).card = M := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range M)
    (p := good)
  simpa using h

/-- Integer form: at most `k` failures gives at least `M - k`
good indices. -/
theorem good_ge_of_bad_le_nat {k : ℕ}
    (h : ((Finset.range M).filter (fun i => ¬ good i)).card ≤ k) :
    M - k ≤ ((Finset.range M).filter good).card := by
  have hpart := good_add_bad (M := M) (good := good)
  omega

/-- Real form: failure count at most `ε·M` gives good count at
least `(1-ε)·M`. -/
theorem good_ge_of_bad_le {ε : ℝ}
    (h : (((Finset.range M).filter (fun i => ¬ good i)).card : ℝ)
      ≤ ε * M) :
    (1 - ε) * M ≤ ((Finset.range M).filter good).card := by
  have hpart := good_add_bad (M := M) (good := good)
  have hcast : (((Finset.range M).filter good).card : ℝ) +
      ((Finset.range M).filter (fun i => ¬ good i)).card = M := by
    exact_mod_cast hpart
  linarith

/-- Union bound over tickets: if each of the `G+1` tickets fails
on at most `B` indices, the failure set has at most `(G+1)·B`
indices. -/
theorem bad_le_union {G B : ℕ} {fail : ℕ → Finset ℕ}
    (hB : ∀ t ∈ Finset.range (G + 1), (fail t).card ≤ B) :
    ((Finset.range (G + 1)).biUnion fail).card ≤ (G + 1) * B := by
  calc ((Finset.range (G + 1)).biUnion fail).card
      ≤ ∑ t ∈ Finset.range (G + 1), (fail t).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.range (G + 1), B :=
        Finset.sum_le_sum hB
    _ = (G + 1) * B := by simp

/-- Combined form: per-ticket failure bound `B` with
`(G+1)·B ≤ ε·M` gives at least `(1-ε)·M` indices carrying all
`G+1` tickets, where `good i` means no ticket fails at `i` and
the failure set is contained in the union of ticket failures. -/
theorem good_ge_of_ticket_bound {G B : ℕ} {ε : ℝ} {fail : ℕ → Finset ℕ}
    (hsub : (Finset.range M).filter (fun i => ¬ good i) ⊆
      (Finset.range (G + 1)).biUnion fail)
    (hB : ∀ t ∈ Finset.range (G + 1), (fail t).card ≤ B)
    (hε : ((G + 1) * B : ℝ) ≤ ε * M) :
    (1 - ε) * M ≤ ((Finset.range M).filter good).card := by
  apply good_ge_of_bad_le
  calc (((Finset.range M).filter (fun i => ¬ good i)).card : ℝ)
      ≤ (((Finset.range (G + 1)).biUnion fail).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((G + 1) * B : ℕ) := by
        exact_mod_cast bad_le_union hB
    _ ≤ ε * M := by exact_mod_cast hε

/-- Variable tolerance form: with failure budget `B` in an
interval of length `M > 0`, taking `ε(M) = B/M` gives good count
at least `M - B` in real form, with exact rounding. -/
theorem good_ge_variable_eps {B : ℕ} (hM : 0 < M)
    (h : ((Finset.range M).filter (fun i => ¬ good i)).card ≤ B) :
    (M : ℝ) - B ≤ ((Finset.range M).filter good).card := by
  have hpart := good_add_bad (M := M) (good := good)
  have hcast : (((Finset.range M).filter good).card : ℝ) +
      ((Finset.range M).filter (fun i => ¬ good i)).card = M := by
    exact_mod_cast hpart
  have hB' : (((Finset.range M).filter (fun i => ¬ good i)).card : ℝ)
      ≤ B := by exact_mod_cast h
  linarith

/-- Explicit savings count `G(M,ε) = ⌊(1-ε)M⌋₊`. -/
noncomputable def savingsCount (M : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor ((1 - ε) * M)

/-- No positive savings follow when `ε ≥ 1`: the guaranteed count
is zero. -/
theorem savingsCount_eq_zero_of_eps_ge_one {ε : ℝ} (hε : 1 ≤ ε) :
    savingsCount M ε = 0 := by
  unfold savingsCount
  apply Nat.floor_eq_zero.mpr
  have : (1 - ε) * (M : ℝ) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
    exact_mod_cast Nat.zero_le M
  linarith

/-- Positive savings exactly in the complementary regime: if
`ε < 1` and `M` passes the cutoff `1/(1-ε)`, the guaranteed
count is positive. -/
theorem savingsCount_pos {ε : ℝ} (hε : ε < 1)
    (hM : 1 < (1 - ε) * M) : 0 < savingsCount M ε := by
  unfold savingsCount
  exact Nat.floor_pos.mpr (le_of_lt hM)

/-- The guaranteed count never exceeds the actual good count
under the failure bound (rounding is safe). -/
theorem savingsCount_le_good {ε : ℝ}
    (h : (((Finset.range M).filter (fun i => ¬ good i)).card : ℝ)
      ≤ ε * M) :
    savingsCount M ε ≤ ((Finset.range M).filter good).card := by
  unfold savingsCount
  exact Nat.floor_le_of_le (good_ge_of_bad_le h)

end IntervalSavingsCore
