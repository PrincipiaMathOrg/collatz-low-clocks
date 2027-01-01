import Collatz.Community.Ledger.ClosureAntiConcentration

-- Uniform odd-run sieve, three half-price charts (abstract core).
-- Exact measure bounds from the part statement; signed-state /
-- chart identification is an explicit caller hypothesis, NOT
-- claimed. First-buyer price test and both open steps remain
-- open. Collatz not proved.

namespace CollatzConjecture.OddRunSieve

theorem measure_bounds : (34:ℚ)/1000 + 33/1000 + 33/1000 = 1/10 := by
  norm_num

theorem each_lt : (33:ℚ)/1000 < 34/1000 ∧ (34:ℚ)/1000 < 1/20 := by
  norm_num

/-- Union bound interface: three caller open-set measures below the
stated bounds sum below 1/10. -/
theorem union_lt {m1 m2 m3 : ℚ}
    (h1 : m1 < 34/1000) (h2 : m2 < 33/1000) (h3 : m3 < 33/1000) :
    m1 + m2 + m3 < 1/10 := by linarith

/-- Signed-state reduction interface: caller reduction predicate
transfers along the odd run. -/
theorem reduction_transfer {reduced : ℕ → Prop} {i : ℕ}
    (h : ∀ i, reduced i) : reduced i := h i

/-- Depth-148 class constant. -/
theorem depth148 : 148 = 4 * 37 := by norm_num

end CollatzConjecture.OddRunSieve
