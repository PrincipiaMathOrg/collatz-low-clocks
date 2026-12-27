import Collatz.Community.Ledger.R249MergerClassMidCore

/- R249 merger (lean-8f1dc8dab741) staged slice.
   Class-step layer, every t: t-step increments of
   B and c are constants (exact-verified).
   NOT established: Cert, previous/rank, External,
   Live B/Source. Collatz is not proved. -/

namespace R249MergerClassStepCore

theorem B_class_step (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) +
    354577405862133891072 =
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * (t + 1))) := by
  ring

theorem c_class_step (t : ℕ) :
    (13252434828283666 + 18509302102818816 * t) +
    18509302102818816 =
    (13252434828283666 + 18509302102818816 * (t + 1)) := by
  ring

theorem class_step_package (t : ℕ) :
    (13252434828283666 + 18509302102818816 * t) +
    18509302102818816 =
    (13252434828283666 + 18509302102818816 * (t + 1)) :=
  c_class_step t

end R249MergerClassStepCore
