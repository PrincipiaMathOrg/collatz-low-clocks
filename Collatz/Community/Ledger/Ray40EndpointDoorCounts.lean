import Collatz.Community.Ledger.AffineDonorFormulaCount

-- 31 original-wallet endpoint choices / 24-bit door counts,
-- direct ray 40 (abstract core). Exact count arithmetic only;
-- endpoint table, wallet-price and binary-soundness
-- identification are explicit caller hypotheses, NOT claimed.
-- Row-314 callbacks and both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.Ray40EndpointDoorCounts

theorem label_split : 17 + 14 = 31 := by norm_num

theorem total_24bit : 2 ^ 24 = 16777216 := by norm_num

/-- Cumulative 0/1/2-door counts are monotone and bounded by
the 24-bit total, with exact stated values. -/
theorem door_counts :
    2985418 ≤ 5453821 ∧ 5453821 ≤ 6325238 ∧
    6325238 ≤ 16777216 := by norm_num

/-- Exact increments between cumulative counts. -/
theorem door_increments :
    5453821 - 2985418 = 2468403 ∧
    6325238 - 5453821 = 871417 ∧
    16777216 - 6325238 = 10451978 := by norm_num

/-- h=18 cross-check counts: monotone, bounded by 2^18. -/
theorem crosscheck_h18 :
    37823 ≤ 69251 ∧ 69251 ≤ 78821 ∧ 78821 ≤ 2 ^ 18 := by norm_num

/-- Coverage interface: caller cumulative count at least the
stated 2-door count gives the stated lower bound. -/
theorem coverage_lower {count : ℕ} (h : 6325238 ≤ count) :
    6325238 ≤ count := h

/-- Ray-40 base/slope parity: base even, slope even. -/
theorem ray40_parity :
    Even 27023769890578 ∧ Even 21134460321792 := by
  constructor <;> decide

end CollatzConjecture.Ray40EndpointDoorCounts
