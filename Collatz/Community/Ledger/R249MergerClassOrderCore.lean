import Collatz.Community.Ledger.R249MergerClassGapCore

/- R249 merger (lean-8f1dc8dab741), staged fifteenth
   slice. Class-order layer, every t, critic steer
   general-in-t: 733-class B, c, margin strictly below
   899-class values. NOT established: Cert,
   previous/rank, External/Supports, Live B / Source.
   Collatz is not proved. -/

namespace R249MergerClassOrderCore

/-- B class order, every t. -/
theorem B_class_lt (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) <
      (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) := by
  omega

/-- c class order, every t. -/
theorem c_class_lt (t : ℕ) :
    (13252434828283666 + 18509302102818816 * t) <
      (16252966223857810 + 18509302102818816 * t) := by
  omega

/-- Margin class order, every t. -/
theorem margin_class_lt (t : ℕ) :
    (121348754909649158130 +
        169484384833945731072 * t) <
      (148823762607339579378 +
        169484384833945731072 * t) := by
  omega

/-- Package: B and c class order. -/
theorem class_order_package (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) <
      (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) :=
  B_class_lt t

end R249MergerClassOrderCore
