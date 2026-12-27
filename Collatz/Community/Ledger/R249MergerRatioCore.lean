import Collatz.Community.Ledger.R249MergerGapCore

/- R249 merger (lean-8f1dc8dab741), staged sixth slice.
   Two-sided ratio bounds, valid for every t in both unbounded
   classes w = 733, 899 (mod 1024), per the critic steer that
   Lean submissions here be general in the unbounded parameter:
   19000 * c < B < 20000 * c, hence in particular
   10000 * c < B and c < B. NOT established: Cert c in situ,
   previous/rank definitions, External/Supports in situ, or
   Live B / Source links. Collatz is not proved. -/

namespace R249MergerRatioCore

/-- 733 class: B is between 19000 c and 20000 c for all t. -/
theorem ratio733 (t : ℕ) :
    19000 * (13252434828283666 + 18509302102818816 * t) <
      59393722813804306 + 346266997912240128 * (733 + 1024 * t) ∧
    59393722813804306 + 346266997912240128 * (733 + 1024 * t) <
      20000 * (13252434828283666 + 18509302102818816 * t) := by
  constructor <;> omega

/-- 899 class: B is between 19000 c and 20000 c for all t. -/
theorem ratio899 (t : ℕ) :
    19000 * (16252966223857810 + 18509302102818816 * t) <
      59393722813804306 + 346266997912240128 * (899 + 1024 * t) ∧
    59393722813804306 + 346266997912240128 * (899 + 1024 * t) <
      20000 * (16252966223857810 + 18509302102818816 * t) := by
  constructor <;> omega

/-- Both classes: c positive and c < B for all t. -/
theorem c_pos_lt_B (t : ℕ) :
    0 < 13252434828283666 + 18509302102818816 * t ∧
    13252434828283666 + 18509302102818816 * t <
      59393722813804306 + 346266997912240128 * (733 + 1024 * t) ∧
    0 < 16252966223857810 + 18509302102818816 * t ∧
    16252966223857810 + 18509302102818816 * t <
      59393722813804306 + 346266997912240128 * (899 + 1024 * t) := by
  refine ⟨by omega, ?_, by omega, ?_⟩ <;> omega

/-- Package: two-sided ratio bounds in both classes. -/
theorem ratio_package (t : ℕ) :
    (19000 * (13252434828283666 + 18509302102818816 * t) <
      59393722813804306 + 346266997912240128 * (733 + 1024 * t)) ∧
    (19000 * (16252966223857810 + 18509302102818816 * t) <
      59393722813804306 + 346266997912240128 * (899 + 1024 * t)) :=
  ⟨(ratio733 t).1, (ratio899 t).1⟩

end R249MergerRatioCore
