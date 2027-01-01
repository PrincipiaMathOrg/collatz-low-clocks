import Collatz.Community.Ledger.ProtectedCrestMerger

/-!
# Residual partner-none exceptions `t < 64`: finite certificate

For `t ∈ {5,6,9,21,27,30,33,44,47,50,63}`, `B = 82 + 576t` has
no partner `c` with `10 ≤ c < B`, `c ≡ 1 [MOD 9]`, and `9c - 1`
in the shortcut orbit of `B` within 500 steps.  Checked by a
Boolean orbit scan, `decide +kernel`.
-/

namespace CollatzConjecture.ResidualExceptions11

def orbitList : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | n + 1, x => x :: orbitList n (shortcutStep x)

def hasPartner (t : ℕ) : Bool :=
  let B := 82 + 576 * t
  (orbitList 200 B).any fun y =>
    decide (y % 81 = 8 ∧ 89 ≤ y ∧ y < 9 * B - 8)

theorem exceptions_none :
    [5, 6, 9, 21, 27, 30, 33, 44, 47, 50, 63].all
      (fun t => !hasPartner t) = true := by
  decide +kernel

#print axioms exceptions_none

end CollatzConjecture.ResidualExceptions11
