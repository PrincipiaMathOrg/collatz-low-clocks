import Collatz.Community.Ledger.R249MergerRankCore

/- R249 merger (lean-8f1dc8dab741), staged fourth slice.
   B-formula and Supports-all-budgets composition over the landed
   rank core, for every t in both unbounded classes w = 733, 899
   (mod 1024): B(w) is strictly increasing in t, the two classes
   give distinct B values at equal t, c(w) < B(w) in both classes,
   and Supports at every budget transports along any map
   preserving Supports. NOT established: Cert c in situ,
   previous/rank definitions, External/Supports in situ, or
   Live B / Source links. Collatz is not proved. -/

namespace R249MergerBudgetCore

open R249MergerCore

/-- B(w) at w = 733 + 1024t is strictly increasing in t. -/
theorem B733_strictMono :
    StrictMono (fun t : ℕ =>
      59393722813804306 + 346266997912240128 * (733 + 1024 * t)) := by
  intro a b hab
  simp only
  have h : 346266997912240128 * (733 + 1024 * a) <
      346266997912240128 * (733 + 1024 * b) := by
    exact (Nat.mul_lt_mul_left (by norm_num)).mpr (by omega)
  omega

/-- The two classes give distinct B values at equal t, with
    the 899 class larger. -/
theorem B899_gt_B733 (t : ℕ) :
    59393722813804306 + 346266997912240128 * (733 + 1024 * t) <
    59393722813804306 + 346266997912240128 * (899 + 1024 * t) := by
  have h : 346266997912240128 * (733 + 1024 * t) <
      346266997912240128 * (899 + 1024 * t) := by
    exact (Nat.mul_lt_mul_left (by norm_num)).mpr (by omega)
  omega

/-- c(w) < B(w) in the 733 class, from the landed
    10000 * c < B bound. -/
theorem c733_lt_B (t : ℕ) :
    13252434828283666 + 18509302102818816 * t <
      59393722813804306 + 346266997912240128 * (733 + 1024 * t) := by
  have h := ten_thousand_c733_lt_B t
  have hpos := c733_pos t
  omega

/-- c(w) < B(w) in the 899 class. -/
theorem c899_lt_B (t : ℕ) :
    16252966223857810 + 18509302102818816 * t <
      59393722813804306 + 346266997912240128 * (899 + 1024 * t) := by
  have h := ten_thousand_c899_lt_B t
  have hpos := c899_pos t
  omega

/-- Supports at every budget transports along any map
    preserving Supports at each budget. -/
theorem supports_all_budgets_transport
    {Supports : ℕ → ℕ → Prop} {transport : ℕ → ℕ} {c : ℕ}
    (hpres : ∀ b, Supports b c → Supports b (transport c))
    (hall : ∀ b, Supports b c) :
    ∀ b, Supports b (transport c) :=
  fun b => hpres b (hall b)

end R249MergerBudgetCore
