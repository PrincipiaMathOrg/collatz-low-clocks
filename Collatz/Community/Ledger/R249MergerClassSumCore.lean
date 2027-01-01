import Collatz.Community.Ledger.R249MergerClassOrderCore

/- R249 merger (lean-8f1dc8dab741) staged slice.
   Class-sum layer, every t, general-in-t: sum of
   733/899-class B values and c values in closed
   form. NOT established: Cert, previous/rank,
   External/Supports, Live B/Source. Not proved. -/

namespace R249MergerClassSumCore

theorem B_class_sum (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) +
    (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) =
    118787445627608612 + 565107740592775888896 +
      709154811724267782144 * t := by
  ring

theorem c_class_sum (t : ℕ) :
    (13252434828283666 + 18509302102818816 * t) +
    (16252966223857810 + 18509302102818816 * t) =
    29505401052141476 + 37018604205637632 * t := by
  ring

theorem class_sum_package (t : ℕ) :
    (13252434828283666 + 18509302102818816 * t) +
    (16252966223857810 + 18509302102818816 * t) =
    29505401052141476 + 37018604205637632 * t :=
  c_class_sum t

end R249MergerClassSumCore
