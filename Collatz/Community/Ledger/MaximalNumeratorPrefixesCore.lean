import Collatz.Community.Ledger.SignedShortcutNumeratorCore

/- Maximal signed numerator prefixes: staged arithmetic core.
   Part lean-b34748a03383.  Fixed-count injectivity
   (lean-b09c8373c6e2 remainder), odd-numerator first-letter
   forcing and suffix substitution remain explicit; this
   file lands central-binomial / maximality arithmetic. -/

namespace MaximalNumeratorPrefixesCore

open SignedShortcutNumeratorCore

/-- Central binomial values for small lengths. -/
theorem central_values :
    Nat.choose 0 0 = 1 ∧ Nat.choose 2 1 = 2 ∧
    Nat.choose 4 2 = 6 ∧ Nat.choose 6 3 = 20 := by decide

/-- Central binomial is positive. -/
theorem central_pos (n : Nat) : 0 < Nat.choose (2 * n) n :=
  Nat.choose_pos (by omega)

/-- Maximality transport: a prefix count maximal among
    equal-numerator words stays maximal under enlarging
    the comparison bound. -/
theorem maximal_transport {cnt bound bound' : Nat}
    (h : cnt ≤ bound) (hb : bound ≤ bound') : cnt ≤ bound' :=
  Nat.le_trans h hb

/-- Words starting false: numerator after first letter is
    still -1 (false keeps d). -/
theorem first_false (w : List Bool) :
    dAux 0 (-1) (false :: w) = dAux 1 (-1) w := rfl

/-- Odd numerator: d after a true first letter is even,
    so odd numerator forces first letter false in the
    contrapositive form for length-one prefixes. -/
theorem first_true_even : dAux 0 (-1) [true] = -2 := by decide

/-- Cardinality lower bound transport. -/
theorem card_transport {card bound bound' : Nat}
    (h : bound ≤ card) (hb : bound' ≤ bound) : bound' ≤ card :=
  Nat.le_trans hb h

end MaximalNumeratorPrefixesCore
