import Collatz.Community.Ledger.R249MergerClassMod3Core

/- Staged slice (lean-8f1dc8dab741): class B gap exact every t.
   NOT established: Cert, previous/rank, External/Supports, Live B/Source.
   Collatz is not proved. -/

namespace R249MergerClassGapCore2
theorem B_class_gap (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) -
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) = 57480321653431861248 := by omega
theorem class_gap_package (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) -
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) = 57480321653431861248 := B_class_gap t
end R249MergerClassGapCore2
