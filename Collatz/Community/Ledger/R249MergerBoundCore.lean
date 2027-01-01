import Collatz.Community.Ledger.R249MergerGrowthCore

/- R249 merger (lean-8f1dc8dab741), staged thirteenth
   slice. Bound layer, every t both classes, critic
   steer general-in-t: B, c, margin at t are at least
   their t=0 values. NOT established: Cert,
   previous/rank, External/Supports, Live B / Source.
   Collatz is not proved. -/

namespace R249MergerBoundCore

/-- B at t at least B at 0, both classes. -/
theorem B_ge_zero (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * 0)) ≤
      (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) ∧
    (59393722813804306 +
        346266997912240128 * (899 + 1024 * 0)) ≤
      (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) := by
  constructor <;> omega

/-- c at t at least c at 0, both classes. -/
theorem c_ge_zero (t : ℕ) :
    (13252434828283666 + 18509302102818816 * 0) ≤
      (13252434828283666 + 18509302102818816 * t) ∧
    (16252966223857810 + 18509302102818816 * 0) ≤
      (16252966223857810 + 18509302102818816 * t) := by
  constructor <;> omega

/-- Margin at t at least margin at 0, both classes. -/
theorem margin_ge_zero (t : ℕ) :
    (121348754909649158130 +
        169484384833945731072 * 0) ≤
      (121348754909649158130 +
        169484384833945731072 * t) ∧
    (148823762607339579378 +
        169484384833945731072 * 0) ≤
      (148823762607339579378 +
        169484384833945731072 * t) := by
  constructor <;> omega

/-- Package: B and c lower bounds. -/
theorem bound_package (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * 0)) ≤
      (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) :=
  (B_ge_zero t).1

end R249MergerBoundCore
