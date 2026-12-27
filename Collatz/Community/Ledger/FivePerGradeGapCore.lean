import Collatz.Community.Ledger.FivePerGradeDepthCore

namespace FivePerGradeGapCore

/-- Third staged slice, five-per-grade descent
(lean-79c60a27f99a): gap arithmetic. Pay budget
`K + 2342 + 36d` exceeds depth bound `6d + 210791`
exactly when scaled gap `K + 30d - 208449` is the
surplus; extra clocks `(d - 326) / 2` reach at least
one for `d ≥ 328` and at least ten for `d ≥ 346`.
Constructive merge, charge, ν₂ sum, cancellation and
compulsory clocks unproved; neither open step
discharged, Collatz not proved. -/
theorem surplus {K d : Nat} (h : 208449 ≤ K + 30 * d) :
    (K + 2342 + 36 * d) - (6 * d + 210791)
      = (K + 30 * d) - 208449 := by omega

theorem extra_clock_pos {d : Nat} (h : 328 ≤ d) :
    1 ≤ (d - 326) / 2 := by omega

theorem extra_clock_ten {d : Nat} (h : 346 ≤ d) :
    10 ≤ (d - 326) / 2 := by omega

theorem package {K d : Nat} (h : 208449 ≤ K + 30 * d)
    (hd : 346 ≤ d) :
    6 * d + 210791 ≤ K + 2342 + 36 * d ∧
      10 ≤ (d - 326) / 2 :=
  ⟨FivePerGradeDepthCore.pay_covers h, extra_clock_ten hd⟩

end FivePerGradeGapCore
