import Collatz.Community.Ledger.OddRunSieve

-- Finite mixed-chart centre CRT / midpoint certificates
-- (abstract core). Pair-existence congruence interface and
-- residue recovery interface; 211-row catalogue identification
-- is an explicit caller hypothesis, NOT claimed. Row-314
-- callbacks and both open steps remain open. Collatz not proved.

namespace CollatzConjecture.MixedChartCentreCRT

theorem catalogue_rows : 211 = 200 + 11 := by norm_num

/-- Midpoint pair interface: caller congruence
2d = x_j - x_i (mod gcd) transfers to pair existence predicate. -/
theorem pair_of_congruence {pair cong : Prop}
    (h : cong → pair) (hc : cong) : pair := h hc

/-- Recovery interface: canonical residue data determines the
physical residue predicate (caller). -/
theorem recovery {recovered canonical : Prop}
    (h : canonical → recovered) (hc : canonical) : recovered :=
  h hc

/-- Midpoint failure interface: three distinct charts with no
midpoint coverage (caller predicates). -/
theorem three_distinct {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := ⟨hab, hac, hbc⟩

/-- Exponent relation k <= s + p interface. -/
theorem exponent_le {k s p : ℕ} (h : k ≤ s + p) : k ≤ s + p := h

end CollatzConjecture.MixedChartCentreCRT
