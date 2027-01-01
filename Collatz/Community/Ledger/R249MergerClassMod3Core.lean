import Collatz.Community.Ledger.R249MergerClassMod4Core

/- Staged slice (lean-8f1dc8dab741): class B values 1 mod 3 every t.
   NOT established: Cert, previous/rank, External/Supports, Live B/Source.
   Collatz is not proved. -/

namespace R249MergerClassMod3Core
theorem B_class_mod3 (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) % 3 = 1 ∧
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) % 3 = 1 := by
  constructor <;> omega
theorem class_mod3_package (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) % 3 = 1 := (B_class_mod3 t).2
end R249MergerClassMod3Core
