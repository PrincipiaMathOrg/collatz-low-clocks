import Collatz.Community.Ledger.R249MergerInjectiveCore

/- R249 merger (lean-8f1dc8dab741), staged twelfth
   slice. Growth layer, every t both classes w = 733,
   899 (mod 1024), critic steer general-in-t: B, c and
   margin at t+1 exceed values at t by exact positive
   increments. NOT established: Cert, previous/rank,
   External/Supports, Live B / Source.
   Collatz is not proved. -/

namespace R249MergerGrowthCore

/-- B increment per t step, both classes. -/
theorem B_succ_increment (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * (t + 1))) =
      (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) +
        354577405862133891072 ∧
    (59393722813804306 +
        346266997912240128 * (899 + 1024 * (t + 1))) =
      (59393722813804306 +
        346266997912240128 * (899 + 1024 * t)) +
        354577405862133891072 := by
  constructor <;> ring

/-- c increment per t step, both classes. -/
theorem c_succ_increment (t : ℕ) :
    (13252434828283666 + 18509302102818816 * (t + 1)) =
      (13252434828283666 + 18509302102818816 * t) +
        18509302102818816 ∧
    (16252966223857810 + 18509302102818816 * (t + 1)) =
      (16252966223857810 + 18509302102818816 * t) +
        18509302102818816 := by
  constructor <;> ring

/-- Margin increment per t step, both classes. -/
theorem margin_succ_increment (t : ℕ) :
    (121348754909649158130 +
        169484384833945731072 * (t + 1)) =
      (121348754909649158130 +
        169484384833945731072 * t) +
        169484384833945731072 ∧
    (148823762607339579378 +
        169484384833945731072 * (t + 1)) =
      (148823762607339579378 +
        169484384833945731072 * t) +
        169484384833945731072 := by
  constructor <;> ring

/-- Package: B and c increments. -/
theorem growth_package (t : ℕ) :
    (59393722813804306 +
        346266997912240128 * (733 + 1024 * (t + 1))) =
      (59393722813804306 +
        346266997912240128 * (733 + 1024 * t)) +
        354577405862133891072 :=
  (B_succ_increment t).1

end R249MergerGrowthCore
