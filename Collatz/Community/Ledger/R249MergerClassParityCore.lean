import Collatz.Community.Ledger.R249MergerClassStepCore

/- R249 merger (lean-8f1dc8dab741) staged slice.
   Class-parity layer, every t: B values even.
   NOT established: Cert, previous/rank, External,
   Live B/Source. Collatz is not proved. -/

namespace R249MergerClassParityCore

theorem B_class_even (t : ℕ) :
    Even (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) ∧
    Even (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) := by
  constructor
  · exact ⟨29696861406902153 +
      173133498956120064 * (733 + 1024 * t), by ring⟩
  · exact ⟨29696861406902153 +
      173133498956120064 * (899 + 1024 * t), by ring⟩

theorem class_parity_package (t : ℕ) :
    Even (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) :=
  (B_class_even t).1

end R249MergerClassParityCore
