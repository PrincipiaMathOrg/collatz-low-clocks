import Mathlib

/- Finite-core slack triple bounds (lean-f prep,
   do-not-submit until FiniteCoreSlackPair lands).
   Consumer: Ellison finite core / slack finite checks:
   three window totals combine through max/min exactly.
   Abstract rational algebra only; no external
   constant, absorption NOT asserted. -/

namespace Collatz.Community.Ledger.FiniteCoreSlackTriple

/-- First total is at most the triple maximum. -/
theorem le_max_first (a b c : ℚ) : a ≤ max (max a b) c :=
  le_trans (le_max_left a b) (le_max_left (max a b) c)

/-- Second total is at most the triple maximum. -/
theorem le_max_second (a b c : ℚ) : b ≤ max (max a b) c :=
  le_trans (le_max_right a b) (le_max_left (max a b) c)

/-- Third total is at most the triple maximum. -/
theorem le_max_third (a b c : ℚ) : c ≤ max (max a b) c :=
  le_max_right (max a b) c

/-- Triple maximum fits a budget all three totals fit. -/
theorem max_le_of_le (a b c d : ℚ)
    (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) :
    max (max a b) c ≤ d :=
  max_le (max_le ha hb) hc

/-- Triple minimum is at most the first total. -/
theorem min_le_first (a b c : ℚ) : min (min a b) c ≤ a :=
  le_trans (min_le_left (min a b) c) (min_le_left a b)

/-- Triple minimum is at most the second total. -/
theorem min_le_second (a b c : ℚ) : min (min a b) c ≤ b :=
  le_trans (min_le_left (min a b) c) (min_le_right a b)

/-- A floor all three totals clear is at most the triple minimum. -/
theorem le_min_of_le (a b c d : ℚ)
    (ha : d ≤ a) (hb : d ≤ b) (hc : d ≤ c) :
    d ≤ min (min a b) c :=
  le_min (le_min ha hb) hc

end Collatz.Community.Ledger.FiniteCoreSlackTriple
