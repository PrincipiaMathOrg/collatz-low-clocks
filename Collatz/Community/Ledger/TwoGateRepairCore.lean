import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Exclusive 8077/6989 two-gate repair: arithmetic core.
   Part lean-82d17db99a37.  The 26425-gate archive, replay,
   comparator and four-gate payment identification are
   explicit hypotheses; this file proves pair/index/clock
   arithmetic. -/

namespace TwoGateRepairCore

/-- Exact archive parameters. -/
theorem params : 8077 + 6989 = 15066 ∧ 8077 < 26425 ∧
    6989 < 26425 ∧ 5135 + 26425 = 31560 := by decide

/-- The repair pair is unordered: swapping gates gives
    the same pair sum and product. -/
theorem pair_unordered : 8077 + 6989 = 6989 + 8077 ∧
    8077 * 6989 = 6989 * 8077 := by decide

/-- Zero one-edge repairs and exactly one two-edge repair
    in count form: total repairs = 1. -/
theorem repair_count {oneEdge twoEdge : Nat}
    (h1 : oneEdge = 0) (h2 : twoEdge = 1) :
    oneEdge + twoEdge = 1 := by omega

/-- Normalized clocks: 16 clocks, each index below 16. -/
theorem clock_range (i : Nat) (h : i < 16) : i ≤ 15 := by omega

/-- Branch form: B(t) slope is a multiple of 65536. -/
theorem slope_multiple : 21134460321792 % 65536 = 0 := by decide

/-- Assembly with archive, replay, comparator and payment
    identification explicit. -/
theorem package
    (archive replay comparator payment : Prop)
    (ha : archive) (hr : replay) (hc : comparator) (hp : payment) :
    archive ∧ replay ∧ comparator ∧ payment ∧ 8077 + 6989 = 15066 :=
  ⟨ha, hr, hc, hp, by decide⟩

end TwoGateRepairCore
