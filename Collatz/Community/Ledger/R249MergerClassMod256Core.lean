import Collatz.Community.Ledger.R249MergerClassMod128Core

/- Staged slice (lean-8f1dc8dab741): class B values 18 mod 256 every t.
   NOT established: Cert, previous/rank, External/Supports, Live B/Source.
   Collatz is not proved. -/

namespace R249MergerClassMod256Core
theorem B_class_mod256 (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) % 256 = 18 ∧
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) % 256 = 18 := by
  constructor <;> omega
theorem class_mod256_package (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) % 256 = 18 := (B_class_mod256 t).1
end R249MergerClassMod256Core
