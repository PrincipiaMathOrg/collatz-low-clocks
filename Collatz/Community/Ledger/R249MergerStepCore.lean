import Collatz.Community.Ledger.R249MergerOrderCore

/- R249 merger (lean-8f1dc8dab741), staged ninth slice.
   t-step layer, valid for every t in both unbounded
   classes w = 733, 899 (mod 1024), per the critic steer:
   a unit t step advances B by exactly
   354577405862133891072, c by 18509302102818816, and the
   margin by 169484384833945731072, in both classes.
   NOT established: Cert, previous/rank,
   External/Supports, Live B / Source. Collatz is not
   proved. -/

namespace R249MergerStepCore

/-- Unit t step advances B by a fixed constant, 733 class. -/
theorem B_step_733 (t : ℕ) :
    (59393722813804306 +
      346266997912240128 * (733 + 1024 * (t + 1))) =
    (59393722813804306 +
      346266997912240128 * (733 + 1024 * t)) +
      354577405862133891072 := by
  omega

/-- Unit t step advances B by the same constant, 899 class. -/
theorem B_step_899 (t : ℕ) :
    (59393722813804306 +
      346266997912240128 * (899 + 1024 * (t + 1))) =
    (59393722813804306 +
      346266997912240128 * (899 + 1024 * t)) +
      354577405862133891072 := by
  omega

/-- Unit t step advances c by a fixed constant, both classes. -/
theorem c_step (t : ℕ) :
    (13252434828283666 + 18509302102818816 * (t + 1) =
      (13252434828283666 + 18509302102818816 * t) +
        18509302102818816) ∧
    (16252966223857810 + 18509302102818816 * (t + 1) =
      (16252966223857810 + 18509302102818816 * t) +
        18509302102818816) := by
  constructor <;> omega

/-- Unit t step advances margin by a fixed constant. -/
theorem margin_step (t : ℕ) :
    (121348754909649158130 +
      169484384833945731072 * (t + 1) =
      (121348754909649158130 +
        169484384833945731072 * t) +
        169484384833945731072) ∧
    (148823762607339579378 +
      169484384833945731072 * (t + 1) =
      (148823762607339579378 +
        169484384833945731072 * t) +
        169484384833945731072) := by
  constructor <;> omega

/-- Package: B and c steps in the 733 class, every t. -/
theorem step_package (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * (t + 1))) =
      (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) +
        354577405862133891072 ∧
    (13252434828283666 + 18509302102818816 * (t + 1) =
      (13252434828283666 + 18509302102818816 * t) +
        18509302102818816) :=
  ⟨B_step_733 t, (c_step t).1⟩

end R249MergerStepCore
