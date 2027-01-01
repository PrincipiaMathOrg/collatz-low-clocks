import Collatz.Community.Ledger.R249MergerBudgetCore

/- R249 merger (lean-8f1dc8dab741), staged fifth slice.
   Gap-growth and class-separation layer over the landed budget
   core, for every t in both unbounded classes w = 733, 899
   (mod 1024): the margin B(w) - 10000 * c(w) is an explicit
   affine function of t with positive slope, the 899 class has
   strictly larger c and B than the 733 class at equal t, and
   9 * c - 1 < B in both classes. NOT established: Cert c in
   situ, previous/rank definitions, External/Supports in situ,
   or Live B / Source links. Collatz is not proved. -/

namespace R249MergerGapCore

open R249MergerCore

/-- Exact margin in the 733 class: B - 10000 * c grows affinely
    in t with slope 169484384833945731072. -/
theorem gap733 (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) -
      10000 * (13252434828283666 + 18509302102818816 * t) =
    121348754909649158130 + 169484384833945731072 * t := by
  have h : 346266997912240128 * (733 + 1024 * t) =
      253813709469672013824 + 354577405862133891072 * t := by ring
  omega

/-- Exact margin in the 899 class. -/
theorem gap899 (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) -
      10000 * (16252966223857810 + 18509302102818816 * t) =
    148823762607339579378 + 169484384833945731072 * t := by
  have h : 346266997912240128 * (899 + 1024 * t) =
      311294031123103875072 + 354577405862133891072 * t := by ring
  omega

/-- The 899 margin exceeds the 733 margin at equal t. -/
theorem gap899_gt_gap733 (t : ℕ) :
    121348754909649158130 + 169484384833945731072 * t <
    148823762607339579378 + 169484384833945731072 * t := by
  omega

/-- The 899 class has strictly larger c at equal t. -/
theorem c899_gt_c733 (t : ℕ) :
    13252434828283666 + 18509302102818816 * t <
    16252966223857810 + 18509302102818816 * t := by
  omega

/-- Both margins are strictly increasing in t. -/
theorem gap_strictMono :
    StrictMono (fun t : ℕ =>
      121348754909649158130 + 169484384833945731072 * t) ∧
    StrictMono (fun t : ℕ =>
      148823762607339579378 + 169484384833945731072 * t) := by
  constructor <;> intro a b hab <;> simp only <;> omega

/-- Package: in both classes 9 * c - 1 < B and 10000 * c < B,
    for every t. -/
theorem merger_bounds_package (t : ℕ) :
    9 * (13252434828283666 + 18509302102818816 * t) - 1 <
      59393722813804306 + 346266997912240128 * (733 + 1024 * t) ∧
    9 * (16252966223857810 + 18509302102818816 * t) - 1 <
      59393722813804306 + 346266997912240128 * (899 + 1024 * t) :=
  ⟨nine_c733_sub_one_lt_B t, nine_c899_sub_one_lt_B t⟩

end R249MergerGapCore
