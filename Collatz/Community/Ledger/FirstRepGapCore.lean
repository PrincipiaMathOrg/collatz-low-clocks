import Collatz.Community.Ledger.FirstRepPeriodCore

namespace FirstRepGapCore

/-- Third staged slice, first-representative cutoff
(lean-0a2c313281e2): gap arithmetic. Period `2^28`
exceeds `2^30 / 4` equality form `4 * 2^28 = 2^30`;
representative at most period minus one; 23 offsets
split has one side at most 11. Instantiation, chart
identification, tie case and callback unproved; neither
open step discharged, Collatz not proved. -/
theorem period_gap : 4 * 2 ^ 28 = 2 ^ 30 ∧
    2 ^ 28 - 1 = 268435455 := by norm_num

theorem rep_le {r : Nat} (h : r < 2 ^ 28) :
    r ≤ 268435455 := by
  have := FirstRepPeriodCore.rep_lt h; omega

theorem offset_half {a b : Nat} (h : a + b = 23) :
    a ≤ 11 ∨ b ≤ 11 := by omega

theorem package {a b r : Nat} (h : a + b = 23)
    (hr : r < 2 ^ 28) :
    (a ≤ 11 ∨ b ≤ 11) ∧ r ≤ 268435455 :=
  ⟨offset_half h, rep_le hr⟩

end FirstRepGapCore
