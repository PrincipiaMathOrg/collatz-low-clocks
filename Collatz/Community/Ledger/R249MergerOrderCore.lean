import Collatz.Community.Ledger.R249MergerDiffCore

/- R249 merger (lean-8f1dc8dab741), staged eighth slice.
   Class-order layer, valid for every t in both unbounded
   classes w = 733, 899 (mod 1024), per the critic steer:
   the 899 class strictly exceeds the 733 class in B, c
   and margin, all quantities are positive, and both
   margins exceed their c values by four orders of
   magnitude. NOT established: Cert, previous/rank,
   External/Supports, Live B / Source. Collatz is not
   proved. -/

namespace R249MergerOrderCore

/-- B is strictly larger in the 899 class, every t. -/
theorem B_order (t : ℕ) :
    59393722813804306 + 346266997912240128 * (733 + 1024 * t) <
    59393722813804306 + 346266997912240128 * (899 + 1024 * t) := by
  omega

/-- c is strictly larger in the 899 class, every t. -/
theorem c_order (t : ℕ) :
    13252434828283666 + 18509302102818816 * t <
    16252966223857810 + 18509302102818816 * t := by
  omega

/-- Margin is strictly larger in the 899 class, every t. -/
theorem margin_order (t : ℕ) :
    121348754909649158130 + 169484384833945731072 * t <
    148823762607339579378 + 169484384833945731072 * t := by
  omega

/-- Margins exceed 10000 c in both classes, every t
    (strict form of the budget inequalities). -/
theorem margin_gt (t : ℕ) :
    10000 * (13252434828283666 + 18509302102818816 * t) <
      59393722813804306 +
        346266997912240128 * (733 + 1024 * t) ∧
    10000 * (16252966223857810 + 18509302102818816 * t) <
      59393722813804306 +
        346266997912240128 * (899 + 1024 * t) := by
  constructor <;> omega

/-- Package: class order in B, c and margin, every t. -/
theorem order_package (t : ℕ) :
    13252434828283666 + 18509302102818816 * t <
        16252966223857810 + 18509302102818816 * t ∧
    121348754909649158130 + 169484384833945731072 * t <
        148823762607339579378 + 169484384833945731072 * t :=
  ⟨c_order t, margin_order t⟩

end R249MergerOrderCore
