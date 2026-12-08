import Collatz.Community.Ledger.MonksArithmetic

/-! Full Monks arithmetic-progression sufficiency for the ordinary map.
The complete arithmetic and integer-path proof is in MonksWords and
MonksArithmetic; no structural hypothesis remains. -/

namespace CollatzConjecture.Routes.ArithmeticProgressionSufficiency

theorem progression_merger (A B n : ℕ) (hB : 0 < B) (hn : 0 < n) :
    ∃ k i j : ℕ, 0 < A + B * k ∧
      collatzStep^[i] n = collatzStep^[j] (A + B * k) :=
  CollatzConjecture.Monks.progression_merger_above A B n 0 hB hn

end CollatzConjecture.Routes.ArithmeticProgressionSufficiency
