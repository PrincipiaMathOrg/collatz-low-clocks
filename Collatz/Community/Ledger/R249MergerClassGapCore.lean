import Collatz.Community.Ledger.R249MergerBoundCore

/- R249 merger (lean-8f1dc8dab741), staged fourteenth
   slice. Class-gap layer, every t, critic steer
   general-in-t: 899-class B exceeds 733-class B by an
   exact constant; c and margin class gaps exact.
   NOT established: Cert, previous/rank,
   External/Supports, Live B / Source.
   Collatz is not proved. -/

namespace R249MergerClassGapCore

/-- B class gap exact, every t. -/
theorem B_class_gap (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) =
      (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) +
        57480321653431861248 := by
  ring

/-- c class gap exact, every t. -/
theorem c_class_gap (t : ℕ) :
    (16252966223857810 + 18509302102818816 * t) =
      (13252434828283666 + 18509302102818816 * t) +
        3000531395574144 := by
  ring

/-- Margin class gap exact, every t. -/
theorem margin_class_gap (t : ℕ) :
    (148823762607339579378 +
        169484384833945731072 * t) =
      (121348754909649158130 +
        169484384833945731072 * t) +
        27475007697690421248 := by
  ring

/-- Package: B and c class gaps. -/
theorem class_gap_package (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) =
      (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) +
        57480321653431861248 :=
  B_class_gap t

end R249MergerClassGapCore
