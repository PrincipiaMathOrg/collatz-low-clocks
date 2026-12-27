import Collatz.Community.Ledger.R249MergerStepCore

/- R249 merger (lean-8f1dc8dab741), staged tenth slice.
   t-monotonicity layer, valid for every t in both
   unbounded classes w = 733, 899 (mod 1024), per the
   critic steer: B, c and margin are strictly monotone
   in t in both classes. NOT established: Cert,
   previous/rank, External/Supports, Live B / Source.
   Collatz is not proved. -/

namespace R249MergerMonoCore

/-- B strictly monotone in t, 733 class. -/
theorem B_strictMono_733 :
    StrictMono (fun t : ℕ =>
      59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) := by
  intro a b hab
  simp only
  omega

/-- B strictly monotone in t, 899 class. -/
theorem B_strictMono_899 :
    StrictMono (fun t : ℕ =>
      59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) := by
  intro a b hab
  simp only
  omega

/-- c strictly monotone in t, both classes. -/
theorem c_strictMono :
    StrictMono (fun t : ℕ =>
      13252434828283666 + 18509302102818816 * t) ∧
    StrictMono (fun t : ℕ =>
      16252966223857810 + 18509302102818816 * t) := by
  constructor <;> intro a b hab <;> simp only <;> omega

/-- Margin strictly monotone in t, both classes. -/
theorem margin_strictMono :
    StrictMono (fun t : ℕ =>
      121348754909649158130 +
        169484384833945731072 * t) ∧
    StrictMono (fun t : ℕ =>
      148823762607339579378 +
        169484384833945731072 * t) := by
  constructor <;> intro a b hab <;> simp only <;> omega

/-- Package: B monotonicity in both classes. -/
theorem mono_package :
    StrictMono (fun t : ℕ =>
      59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) ∧
    StrictMono (fun t : ℕ =>
      59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) :=
  ⟨B_strictMono_733, B_strictMono_899⟩

end R249MergerMonoCore
