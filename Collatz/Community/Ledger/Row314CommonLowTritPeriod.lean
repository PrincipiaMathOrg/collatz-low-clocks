import Collatz.Community.Ledger.Row314CommonTernaryCounting

namespace CollatzConjecture.Row314CommonLowTritPeriod

open Row314CommonTernaryCounting (Tree read)

/-- The decoded membership test at depth d depends only on the first d trits. -/
theorem period (d : Nat) (t : Tree) (n k : Nat) :
    read d t (n + 3^d * k) = read d t n := by
  induction d generalizing t n with
  | zero => cases t <;> rfl
  | succ d ih =>
    cases t with
    | gap => rfl
    | full => rfl
    | fork a b c =>
      have scale : 3^(d+1)*k = 3*(3^d*k) := by rw [pow_succ]; ring
      have units : (n + 3^(d+1)*k) % 3 = n % 3 := by rw [scale]; omega
      have rest : (n + 3^(d+1)*k) / 3 = n / 3 + 3^d*k := by rw [scale]; omega
      change (if (n + 3^(d+1)*k) % 3 = 0 then read d a ((n + 3^(d+1)*k) / 3)
              else if (n + 3^(d+1)*k) % 3 = 1 then read d b ((n + 3^(d+1)*k) / 3)
              else read d c ((n + 3^(d+1)*k) / 3)) =
             (if n % 3 = 0 then read d a (n / 3)
              else if n % 3 = 1 then read d b (n / 3) else read d c (n / 3))
      rw [units, rest, ih a (n / 3), ih b (n / 3), ih c (n / 3)]

theorem reduce (d : Nat) (t : Tree) (n : Nat) :
    read d t n = read d t (n % 3^d) := by
  have e := period d t (n % 3^d) (n / 3^d)
  rwa [Nat.mod_add_div] at e

#print axioms period
#print axioms reduce

end CollatzConjecture.Row314CommonLowTritPeriod
