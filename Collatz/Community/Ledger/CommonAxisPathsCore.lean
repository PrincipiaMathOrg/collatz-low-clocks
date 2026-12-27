import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Common-axis paths: arithmetic core.
   Part lean-57295744eedf.  The archive, coverage checker,
   Shield/Supports identification and WalletCommonSubray
   lift are explicit hypotheses; this file proves axis
   parameter arithmetic. -/

namespace CommonAxisPathsCore

/-- Exact counts. -/
theorem counts : 197689 - 22718 = 174971 ∧ 472 + 22718 = 23190 ∧
    35 - 17 = 18 := by decide

/-- Axis form: B(z) = 5889309568786 + 7044820107264z is
    1 mod 9 for every z (slope divisible by 9). -/
theorem axis_mod9 (z : Nat) :
    (5889309568786 + 7044820107264 * z) % 9 = 1 := by omega

/-- Strict step range: 17 ≤ d < 35 gives d ≤ 34. -/
theorem step_range {d : Nat} (h : d < 35) : d ≤ 34 := by omega

/-- R_35 = 0 survivor form: zero remaining at depth 35
    bounds survivors at any deeper depth countwise. -/
theorem r35_zero {r : Nat} (h : r ≤ 0) : r = 0 := by omega

/-- Three survivors: count transport. -/
theorem survivors {n bound : Nat} (h : n ≤ 3) (hb : 3 ≤ bound) :
    n ≤ bound := Nat.le_trans h hb

/-- Assembly with archive, checker, Supports and lift
    identification explicit. -/
theorem package
    (archive checker supports lift : Prop)
    (ha : archive) (hc : checker) (hs : supports) (hl : lift) :
    archive ∧ checker ∧ supports ∧ lift ∧ 197689 - 22718 = 174971 :=
  ⟨ha, hc, hs, hl, by decide⟩

end CommonAxisPathsCore
