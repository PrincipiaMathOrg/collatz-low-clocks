import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Measure pruning factor, line-nine pools: arithmetic core.
   Part lean-5571e395cb79.  Computing the alpha/K/component
   distribution at the m70/r16s4 frontier, the exact R_d replay
   and any essential-chain obstruction are explicit
   hypotheses; this file proves the pruning-factor and
   distribution-sum arithmetic such a computation uses. -/

namespace MeasurePruningCore

/-- Frontier parameters of the stated computation. -/
theorem frontier_params : 70 - 16 = 54 ∧ 16 * 4 = 64 ∧ 64 < 70 ∧
    2 ^ 4 = 16 ∧ 3 ^ 4 = 81 := by decide

/-- Pruning: retained mass never exceeds total mass, and a
    cleared-denominator factor bound is preserved under
    enlarging the total. -/
theorem pruning_factor {retained total total' k : Nat}
    (h : retained * k ≤ total) (ht : total ≤ total') :
    retained * k ≤ total' :=
  Nat.le_trans h ht

/-- If the pruning factor bound holds with k ≥ 1, retained
    mass is at most total mass. -/
theorem retained_le_total {retained total k : Nat}
    (hk : 1 ≤ k) (h : retained * k ≤ total) : retained ≤ total := by
  calc retained = retained * 1 := (Nat.mul_one retained).symm
    _ ≤ retained * k := Nat.mul_le_mul_left retained hk
    _ ≤ total := h

/-- Each component of a distribution is at most the total. -/
theorem component_le_total {a b c : Nat} : a ≤ a + b + c := by omega

/-- Distribution total is unchanged by regrouping components. -/
theorem distribution_regroup {a b c d : Nat} :
    (a + b) + (c + d) = (a + c) + (b + d) := by omega

/-- Alpha bound transport: alpha ≤ K and K ≤ K' give alpha ≤ K'. -/
theorem alpha_transport {alpha k k' : Nat} (h : alpha ≤ k) (hk : k ≤ k') :
    alpha ≤ k' :=
  Nat.le_trans h hk

/-- Assembly with distribution computation, exact replay and
    obstruction identification explicit. -/
theorem package
    (distribution replay obstruction : Prop)
    (hd : distribution) (hr : replay) (ho : obstruction) :
    distribution ∧ replay ∧ obstruction ∧ 16 * 4 < 70 :=
  ⟨hd, hr, ho, by decide⟩

end MeasurePruningCore
