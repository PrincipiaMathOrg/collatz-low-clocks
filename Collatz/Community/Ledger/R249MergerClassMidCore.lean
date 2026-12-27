import Collatz.Community.Ledger.R249MergerClassDiffCore

/- R249 merger (lean-8f1dc8dab741) staged slice.
   Class-mid layer, every t: 816-class B strictly
   between 733 and 899 classes.
   NOT established: Cert, previous/rank, External,
   Live B/Source. Collatz is not proved. -/

namespace R249MergerClassMidCore

theorem B_class_mid (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) <
    (59393722813804306 +
        346266997912240128 * (816 + 1024 * t)) ∧
    (59393722813804306 +
        346266997912240128 * (816 + 1024 * t)) <
    (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) := by
  constructor <;> omega

theorem class_mid_package (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (816 + 1024 * t)) <
    (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) :=
  (B_class_mid t).2

end R249MergerClassMidCore
