/-!
# OwnOne parent finite count core (tcejvan19 n-0bb5adf477)

Standalone arithmetic core: among parent indices `h < 20000`, exactly
9961 are even with `h % 512 ≠ 226`.  By the landed characterization
`Row314OwnOneParentIff.ownOne_parent_iff`, these are exactly the
indices with `OwnOne (parent h)`; the bridge file makes that link.

Scope: finite density count only.  It closes no Guarded tile,
discharges neither callback, and does not prove Collatz.
-/

namespace CollatzConjecture.OwnOneDensity9961Core

/-- The residue predicate characterizing OwnOne parents. -/
def ownOneIndex (h : Nat) : Prop := h % 2 = 0 ∧ h % 512 ≠ 226

instance (h : Nat) : Decidable (ownOneIndex h) := by
  unfold ownOneIndex; infer_instance

/-- Exact finite count: 9961 of the first 20000 parent indices. -/
theorem count_lt_20000 :
    ((List.range 20000).filter (fun h => decide (ownOneIndex h))).length
      = 9961 := by
  decide +kernel

/-- The complementary count within the same range. -/
theorem complement_lt_20000 :
    20000 - ((List.range 20000).filter
      (fun h => decide (ownOneIndex h))).length = 10039 := by
  rw [count_lt_20000]

/-- Density bounds in cross-multiplied integer form:
`49/100 < 9961/20000 < 1/2`. -/
theorem density_bounds :
    49 * 20000 < 100 * 9961 ∧ 2 * 9961 < 20000 := by
  decide +kernel

/-- Decomposition check: 10000 even indices minus 39 excluded
`226 mod 512` indices (`226 + 512*k < 20000` iff `k < 39`). -/
theorem decomposition : 10000 - 39 = 9961 ∧ 226 + 512 * 38 < 20000 ∧
    20000 ≤ 226 + 512 * 39 := by
  decide +kernel

end CollatzConjecture.OwnOneDensity9961Core
