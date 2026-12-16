import Collatz.Community.Ledger.Row314LineNineWitnessData001

/-! # Line (3,7,2) n = 2 mod 9 witness shard roots: the 39 roots of the 1 data modules, concatenated in depth-first order.

`roots_tile`: they tile every residue class of `R` (complete and disjoint, from `(0, 0)`).
`all_ok`: every root has an accepted shard. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace CollatzConjecture.Row314LineNineWitness
open CollatzConjecture.Ray40Witness

def roots : List (Nat × Nat) :=
    Row314LineNineWitnessData001.roots

theorem roots_tile : tilesOk roots = true := by decide +kernel

theorem roots_length : roots.length = 39 := by decide +kernel

theorem all_ok : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true := fun p hp =>
  Row314LineNineWitnessData001.all_ok p hp

end CollatzConjecture.Row314LineNineWitness
