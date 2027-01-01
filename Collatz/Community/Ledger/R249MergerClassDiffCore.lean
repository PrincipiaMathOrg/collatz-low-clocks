import Collatz.Community.Ledger.R249MergerClassSumCore

/- R249 merger (lean-8f1dc8dab741) staged slice.
   Class-difference layer, every t: 899-class equals
   733-class plus t-independent constants
   (exact-verified). NOT established: Cert, previous
   /rank, External, Live B. Collatz is not proved. -/

namespace R249MergerClassDiffCore

theorem B_class_diff (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) +
    57480321653431861248 =
    (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) := by
  ring

theorem c_class_diff (t : ℕ) :
    (13252434828283666 + 18509302102818816 * t) +
    3000531395574144 =
    (16252966223857810 + 18509302102818816 * t) := by
  ring

theorem margin_class_diff (t : ℕ) :
    (121348754909649158130 +
        169484384833945731072 * t) +
    27475007697690421248 =
    (148823762607339579378 +
        169484384833945731072 * t) := by
  ring

theorem class_diff_package (t : ℕ) :
    (13252434828283666 + 18509302102818816 * t) +
    3000531395574144 =
    (16252966223857810 + 18509302102818816 * t) :=
  c_class_diff t

end R249MergerClassDiffCore
