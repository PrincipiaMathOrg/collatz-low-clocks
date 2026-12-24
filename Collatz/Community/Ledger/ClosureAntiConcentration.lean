import Collatz.Community.Ledger.GeneratorAnchorClosure

-- Closure anti-concentration missing lemma: conditional
-- consequence (abstract core). Exact constants from the part:
-- unswapped 0.013, swapped 0.28, conditional tail D>=27
-- <= 3.3e-6, total <= 7.6e-6. The lemma itself and Hit/Pass
-- identification are explicit caller hypotheses, NOT claimed;
-- density alone pays no individual B. StepOnS/Q(B) and both
-- open steps remain open. Collatz not proved.

namespace CollatzConjecture.ClosureAntiConcentration

def kUnswapped : ℚ := 13 / 1000

def kSwapped : ℚ := 28 / 100

def tailBound : ℚ := 33 / 10000000

def totalBound : ℚ := 76 / 10000000

theorem k_order : kUnswapped < kSwapped := by
  norm_num [kUnswapped, kSwapped]

theorem tail_lt_total : tailBound < totalBound := by
  norm_num [tailBound, totalBound]

theorem total_lt_one : totalBound < 1 := by norm_num [totalBound]

/-- Conditional hit bound interface (unswapped): caller hit count
bounded by k * factor * pass count. -/
theorem hit_bound_unswapped {hit factor pass : ℚ}
    (h : hit ≤ kUnswapped * factor * pass) :
    hit ≤ (13 / 1000) * factor * pass := h

theorem hit_bound_swapped {hit factor pass : ℚ}
    (h : hit ≤ kSwapped * factor * pass) :
    hit ≤ (28 / 100) * factor * pass := h

/-- Conditional tail consequence interface for D >= 27. -/
theorem tail_le {tail : ℚ} {D : ℕ} (hD : 27 ≤ D)
    (h : tail ≤ tailBound) : tail ≤ 33 / 10000000 := h

theorem total_le_of_tail {total tail rest : ℚ}
    (hsum : total = tail + rest) (ht : tail ≤ tailBound)
    (hr : rest ≤ 43 / 10000000) : total ≤ totalBound := by
  rw [hsum]
  have : tailBound + 43 / 10000000 = totalBound := by
    norm_num [tailBound, totalBound]
  linarith

end CollatzConjecture.ClosureAntiConcentration
