import Collatz.Community.Ledger.GateK24SubWitnessData001

/-! # Gate ray k24, sub-ray t = 25 + 27 s: shard roots

`roots`: the 37 shard roots of the data modules, depth-first; `all_ok`: each has an accepted shard.
`roots_tile`: they tile every residue class. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace CollatzConjecture.GateK24SubWitness
open CollatzConjecture.Axis40Witness (ok tilesOk)

def roots : List (Nat × Nat) :=
    GateK24SubWitnessData001.roots

/-- Accepted shards for `a` and for `b` give accepted shards for `a ++ b`. -/
theorem roots_ok_append {a b : List (Nat × Nat)} (ha : ∀ p ∈ a, ∃ D, ok G CS p.1 p.2 D = true)
    (hb : ∀ p ∈ b, ∃ D, ok G CS p.1 p.2 D = true) : ∀ p ∈ a ++ b, ∃ D, ok G CS p.1 p.2 D = true :=
  fun p hp => (List.mem_append.1 hp).elim (ha p) (hb p)

theorem all_ok : ∀ p ∈ roots, ∃ D, ok G CS p.1 p.2 D = true := GateK24SubWitnessData001.all_ok

theorem roots_tile : tilesOk roots = true := by decide +kernel

end CollatzConjecture.GateK24SubWitness
