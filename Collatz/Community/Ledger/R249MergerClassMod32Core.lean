import Collatz.Community.Ledger.R249MergerClassMod16Core

/- Staged slice (lean-8f1dc8dab741): class B values 18 mod 32 every t.
   NOT established: Cert, previous/rank, External/Supports, Live B/Source.
   Collatz is not proved. -/

namespace R249MergerClassMod32Core
theorem B_class_mod32 (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) % 32 = 18 ∧
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) % 32 = 18 := by
  constructor <;> omega
theorem class_mod32_package (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) % 32 = 18 := (B_class_mod32 t).1
end R249MergerClassMod32Core
