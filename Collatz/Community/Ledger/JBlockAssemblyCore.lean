import Mathlib

/-!
# J maximal/mid-excursion/block assembly: abstract core

Part `lean-7a7b7d80fe25`.  Pointwise block-assembly
interface for R2/J/S(A): an excursion split into blocks,
each block's contribution bounded, maximal excursion
controlled by the sum of block bounds, mid-excursion
truncation monotone.  No averaged/density statement is
claimed (critic note on the part).

Explicit remaining, not proved here: R2/J/S(A) definitions
and constants identification, StepOnS link, toward
`noDivergentOrbit` and `noNontrivialCycle`.  Collatz is
not proved.
-/

namespace JBlockAssemblyCore

/-- Block assembly: total contribution is the sum of block
contributions, bounded by the sum of block bounds. -/
theorem block_assembly {n : ℕ} {contrib bound : Fin n → ℝ}
    (h : ∀ i, contrib i ≤ bound i) :
    ∑ i, contrib i ≤ ∑ i, bound i :=
  Finset.sum_le_sum fun i _ => h i

/-- Maximal excursion: if every pref sum is bounded by
`J`, the maximal excursion is at most `J` (interface form). -/
theorem maximal_le {pref : ℕ → ℝ} {J : ℝ}
    (h : ∀ k, pref k ≤ J) (k : ℕ) :
    pref k ≤ J :=
  h k

/-- Mid-excursion truncation: truncating a nonnegative
contribution sum at any block does not exceed the full sum. -/
theorem truncation_le {n : ℕ} {contrib : Fin n → ℝ}
    (hNonneg : ∀ i, 0 ≤ contrib i) (s : Finset (Fin n)) :
    ∑ i ∈ s, contrib i ≤ ∑ i, contrib i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => hNonneg i)

/-- Two-block assembly with constants: `R2 + J ≤ S` style
budget composition. -/
theorem budget_compose {R2 J S : ℝ} (h : R2 + J ≤ S) :
    R2 ≤ S - J := by
  linarith

/-- S(A) decay interface: if `S A ≤ C / A` for `A ≥ 1`
then `S A ≤ C` (pointwise, no averaging). -/
theorem s_decay_pointwise {S : ℝ → ℝ} {C A : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (h : S A ≤ C / A) :
    S A ≤ C := by
  have h1 : C / A ≤ C := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < A)]
    nlinarith
  exact le_trans h h1

/-- Block count arithmetic: splitting length `L` into
blocks of size `b` needs at most `L / b + 1` blocks
(interface arithmetic anchor). -/
theorem block_count (L b : ℕ) (hb : 0 < b) :
    L / b * b ≤ L ∧ L < (L / b + 1) * b := by
  constructor
  · exact Nat.div_mul_le_self L b
  · have h := Nat.div_add_mod L b; have h2 := Nat.mod_lt L hb; nlinarith [h, h2]

/-- Source form anchor `B = 82 + 576 * u` spacing, the
pointwise target named in the critic note. -/
theorem source_spacing (u : ℕ) :
    (82 + 576 * (u + 1)) = (82 + 576 * u) + 576 := by
  ring

end JBlockAssemblyCore
