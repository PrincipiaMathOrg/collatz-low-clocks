import Collatz.Community.Ledger.R249MergerCore

/- R249 merger persistence and descent (lean-8f1dc8dab741).
   For w = 733, 899 (mod 1024), c = T^[38] B(w) satisfies
   c < B(w), and the arm meeting at clock 16 persists at
   every later clock. NOT established: Cert c, previous/
   rank package, External/Supports, Live B / Source links.
   Collatz is not proved; remainder released open. -/

namespace R249MergerCore

open CollatzConjecture.SelectorThreeMergers

theorem persist_w733 (t k : ℕ) :
    T^[16 + k] (13252434828283666 + 18509302102818816 * t) =
      T^[16 + k] (9 * (13252434828283666 + 18509302102818816 * t) - 1) := by
  rw [Nat.add_comm 16 k, Function.iterate_add]
  simp only [Function.comp_apply, (merger_w733 t).2.1, (merger_w733 t).2.2]

theorem persist_w899 (t k : ℕ) :
    T^[16 + k] (16252966223857810 + 18509302102818816 * t) =
      T^[16 + k] (9 * (16252966223857810 + 18509302102818816 * t) - 1) := by
  rw [Nat.add_comm 16 k, Function.iterate_add]
  simp only [Function.comp_apply, (merger_w899 t).2.1, (merger_w899 t).2.2]

theorem c_lt_B_w733 (t : ℕ) :
    13252434828283666 + 18509302102818816 * t <
      59393722813804306 + 346266997912240128 * (733 + 1024 * t) := by
  have h : 346266997912240128 * (733 + 1024 * t) =
      253813709469672013824 + 354577405862133891072 * t := by ring
  omega

theorem c_lt_B_w899 (t : ℕ) :
    16252966223857810 + 18509302102818816 * t <
      59393722813804306 + 346266997912240128 * (899 + 1024 * t) := by
  have h : 346266997912240128 * (899 + 1024 * t) =
      311294031123103875072 + 354577405862133891072 * t := by ring
  omega

theorem meet_lt_c_w733 (t : ℕ) :
    1326739882024676 + 1853020188851841 * t <
      13252434828283666 + 18509302102818816 * t := by omega

theorem meet_lt_c_w899 (t : ℕ) :
    1627131826701830 + 1853020188851841 * t <
      16252966223857810 + 18509302102818816 * t := by omega

end R249MergerCore
