import Collatz.LowClocks

/-! `lake env lean Axioms.lean` prints the statement and the axioms of the main theorems. CI requires exactly
`propext`, `Classical.choice` and `Quot.sound`. -/

open CollatzConjecture.LowClocks

#check @collatz_conjecture_of_remainingLowClocks
#print axioms collatz_conjecture_of_remainingLowClocks
#print axioms collatz_conjecture_of_lowClocks_at
#print axioms collatz_conjecture_of_lowClocks_R5
