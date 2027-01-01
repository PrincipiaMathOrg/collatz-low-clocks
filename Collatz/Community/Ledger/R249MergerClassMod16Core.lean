import Collatz.Community.Ledger.R249MergerClassMod9Core

/- Staged slice (lean-8f1dc8dab741): class B values 2 mod 16 every t.
   NOT established: Cert, previous/rank, External/Supports, Live B/Source.
   Collatz is not proved. -/

namespace R249MergerClassMod16Core
theorem B_class_mod16 (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) % 16 = 2 ∧
    (59393722813804306 + 346266997912240128 * (899 + 1024 * t)) % 16 = 2 := by
  constructor <;> omega
theorem class_mod16_package (t : ℕ) :
    (59393722813804306 + 346266997912240128 * (733 + 1024 * t)) % 16 = 2 := (B_class_mod16 t).1
end R249MergerClassMod16Core
