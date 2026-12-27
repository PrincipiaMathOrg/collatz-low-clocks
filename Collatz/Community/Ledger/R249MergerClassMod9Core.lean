import Collatz.Community.Ledger.R249MergerClassStepGapCore

/- Staged slice (lean-8f1dc8dab741): class B values 1 mod 9 every t.
   NOT established: Cert, previous/rank, External/Supports, Live B/Source.
   Collatz is not proved. -/

namespace R249MergerClassMod9Core
theorem B_class_mod9 (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) % 9 = 1 ∧
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) % 9 = 1 := by
  constructor <;> omega
theorem class_mod9_package (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) % 9 = 1 := (B_class_mod9 t).1
end R249MergerClassMod9Core
