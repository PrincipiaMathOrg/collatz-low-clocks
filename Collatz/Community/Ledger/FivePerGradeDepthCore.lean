import Collatz.Community.Ledger.FivePerGradeCore

namespace FivePerGradeDepthCore

/-- Second staged slice, five-per-grade descent
(lean-79c60a27f99a): depth/pay arithmetic. Total depth
bound `6d + 5ℓ + 11` at `ℓ = 42156` is `6d + 210791`;
pay budget `K + 2342 + 36d` covers it whenever
`208449 ≤ K + 30d`; extra-clock floor `(d - 326) / 2`
is monotone and vanishes for `d ≤ 327`. Constructive
merge, fifth-power charge, ν₂ sum, cancellation and
compulsory clocks unproved; neither open step
discharged, Collatz not proved. -/
theorem depth_const (d : Nat) :
    6 * d + 5 * 42156 + 11 = 6 * d + 210791 := by ring

theorem pay_covers {K d : Nat} (h : 208449 ≤ K + 30 * d) :
    6 * d + 210791 ≤ K + 2342 + 36 * d := by omega

theorem extra_clock_mono {d e : Nat} (h : d ≤ e) :
    (d - 326) / 2 ≤ (e - 326) / 2 := by omega

theorem extra_clock_small {d : Nat} (h : d ≤ 327) :
    (d - 326) / 2 = 0 := by omega

theorem package {K d : Nat} (h : 208449 ≤ K + 30 * d) :
    6 * d + 5 * 42156 + 11 ≤ K + 2342 + 36 * d := by
  rw [depth_const]; exact pay_covers h

end FivePerGradeDepthCore
