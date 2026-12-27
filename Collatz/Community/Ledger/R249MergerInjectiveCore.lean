import Collatz.Community.Ledger.R249MergerMonoCore

/- R249 merger (lean-8f1dc8dab741), staged eleventh
   slice. Injectivity layer, valid for every t in both
   unbounded classes w = 733, 899 (mod 1024), per the
   critic steer: B, c and margin are injective in t in
   both classes, so distinct t give distinct values.
   NOT established: Cert, previous/rank,
   External/Supports, Live B / Source.
   Collatz is not proved. -/

namespace R249MergerInjectiveCore

open R249MergerMonoCore

/-- B injective in t, both classes. -/
theorem B_injective :
    Function.Injective (fun t : ℕ =>
      59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) ∧
    Function.Injective (fun t : ℕ =>
      59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) :=
  ⟨B_strictMono_733.injective, B_strictMono_899.injective⟩

/-- c injective in t, both classes. -/
theorem c_injective :
    Function.Injective (fun t : ℕ =>
      13252434828283666 + 18509302102818816 * t) ∧
    Function.Injective (fun t : ℕ =>
      16252966223857810 + 18509302102818816 * t) :=
  ⟨c_strictMono.1.injective, c_strictMono.2.injective⟩

/-- Margin injective in t, both classes. -/
theorem margin_injective :
    Function.Injective (fun t : ℕ =>
      121348754909649158130 +
        169484384833945731072 * t) ∧
    Function.Injective (fun t : ℕ =>
      148823762607339579378 +
        169484384833945731072 * t) :=
  ⟨margin_strictMono.1.injective,
    margin_strictMono.2.injective⟩

/-- Package: B and c injectivity in both classes. -/
theorem injective_package :
    Function.Injective (fun t : ℕ =>
      59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) ∧
    Function.Injective (fun t : ℕ =>
      13252434828283666 + 18509302102818816 * t) :=
  ⟨B_injective.1, c_injective.1⟩

end R249MergerInjectiveCore
