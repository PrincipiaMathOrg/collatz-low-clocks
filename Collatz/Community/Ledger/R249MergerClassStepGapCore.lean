import Collatz.Community.Ledger.R249MergerClassGapCore2

/- Staged slice (lean-8f1dc8dab741): class B step in t exact.
   NOT established: Cert, previous/rank, External/Supports, Live B/Source.
   Collatz is not proved. -/

namespace R249MergerClassStepGapCore
theorem B_class_step (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * (t + 1))) -
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) = 354577405862133891072 := by omega
theorem class_step_package (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * (t + 1))) -
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) = 354577405862133891072 := B_class_step t
end R249MergerClassStepGapCore
