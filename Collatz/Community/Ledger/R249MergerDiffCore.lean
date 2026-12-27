import Collatz.Community.Ledger.R249MergerRatioCore

/- R249 merger (lean-8f1dc8dab741), staged seventh slice.
   Class-difference layer, valid for every t in both unbounded
   classes w = 733, 899 (mod 1024), per the critic steer:
   the 899 class exceeds the 733 class by exact constants in
   B, in c, and in the B - 10000 c margin, independent of t.
   NOT established: Cert c in situ, previous/rank
   definitions, External/Supports in situ, or Live B /
   Source links. Collatz is not proved. -/

namespace R249MergerDiffCore

/-- B difference between classes is constant in t. -/
theorem B_diff (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) -
      (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) =
    57480321653431861248 := by
  omega

/-- c difference between classes is constant in t. -/
theorem c_diff (t : ℕ) :
    (16252966223857810 + 18509302102818816 * t) -
      (13252434828283666 + 18509302102818816 * t) =
    3000531395574144 := by
  omega

/-- Margin difference between classes is constant in t. -/
theorem margin_diff (t : ℕ) :
    (148823762607339579378 + 169484384833945731072 * t) -
      (121348754909649158130 + 169484384833945731072 * t) =
    27475007697690421248 := by
  omega

/-- Package: all three class differences, every t. -/
theorem diff_package (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) -
        (59393722813804306 +
          346266997912240128 * (733 + 1024 * t)) =
      57480321653431861248 ∧
    (16252966223857810 + 18509302102818816 * t) -
        (13252434828283666 + 18509302102818816 * t) =
      3000531395574144 :=
  ⟨B_diff t, c_diff t⟩

end R249MergerDiffCore
