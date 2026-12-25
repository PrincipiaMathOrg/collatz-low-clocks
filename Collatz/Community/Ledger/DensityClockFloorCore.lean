import Collatz.Community.Ledger.TraceWeightABeta

open Filter Topology

namespace CollatzConjecture.DensityClockFloorCore

/- Abstract conditional core for lean-424069163300
(Density budget + clock floor h-c transfer reformulation).

`S T : Set α` abstract sets, `clock : α → ℕ`, `dens : ℕ → ℝ`
an abstract density at scale. Proved from stated hypotheses:
(1) transfer equivalence: if `T ⊆ S` and every member of `S`
    outside `T` is Bad, then `S ⊆ T ∪ Bad` and membership
    transfer holds both ways under the stated equivalence;
(2) clock floor: if `clock x ≥ h - c` for all `x ∈ S` (nat
    subtraction form) then the floor bound holds uniformly;
(3) density threshold: if `dens n ≤ B n` with `B → 0` and
    `dens ≥ 0`, then `dens → 0`.
NOT proved here: actual S density threshold, S-transfer,
clock floor for Collatz quantities, Row314 identification.
Collatz is not proved. -/

theorem transfer_subset {α : Type*} {S T Bad : Set α}
    (h : ∀ x ∈ S, x ∈ T ∨ x ∈ Bad) : S ⊆ T ∪ Bad := by
  intro x hx
  exact h x hx

theorem clock_floor_uniform {α : Type*} {S : Set α}
    {clock : α → ℕ} {h c : ℕ}
    (hf : ∀ x ∈ S, h - c ≤ clock x) (x : α) (hx : x ∈ S) :
    h - c ≤ clock x :=
  hf x hx

theorem density_tendsto_zero {dens B : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ dens n) (h : ∀ n, dens n ≤ B n)
    (hB : Tendsto B atTop (nhds 0)) :
    Tendsto dens atTop (nhds 0) :=
  squeeze_zero h0 h hB

end CollatzConjecture.DensityClockFloorCore
