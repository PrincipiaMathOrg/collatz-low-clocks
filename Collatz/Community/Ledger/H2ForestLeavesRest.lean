/- H2 forest leaf checker chunk Rest (16 leaves), standalone
   apart from H2ForestData.  Per-leaf contact evaluation by kernel
   `decide`; soundness is H2Forest.chain_sound.  Payload kelvinleung
   n-1c7b7ea2eb, audit n-05c983c199.  No callback discharged alone. -/
import Collatz.Community.Ledger.H2ForestData

namespace H2Forest

def leavesRest : List (Nat × Nat × List Int) := [
    (0, 8, [1, -76]),
    (2, 8, [1, -53, 57, 51, 52, 48, -59, -76]),
    (6, 16, [1, -76]),
    (14, 32, [1, -8, 60, -63, -56, 10, -62, -76]),
    (30, 256, [1, -8, 68, 50, 116, 11, -59, -76]),
    (158, 256, [1, -8, 68, 49, -9, -59, -76]),
    (94, 256, [1, -121, 145, 148, 149, -144, -134, 44, 113, 156, -86, -76]),
    (222, 256, [1, -121, 78]),
    (62, 64, [1, -8, 10, -62, -76]),
    (5, 16, [1, 39, -20]),
    (13, 64, [1, -70, 101, 104, -167, 103, -69, -23]),
    (45, 256, [1, 166, -76]),
    (173, 256, [1, -76]),
    (109, 128, [3, 47, 168, -70, 101, 104, -167, 103, -69, -23]),
    (29, 32, [1, -69, -23]),
    (3, 4, [1, -76])]

theorem leavesRest_check :
    (leavesRest.all leafCheck) = true := by decide +kernel

theorem leafCheck_of_mem_Rest {leaf : Nat × Nat × List Int}
    (h : leaf ∈ leavesRest) : leafCheck leaf = true :=
  List.all_eq_true.mp leavesRest_check leaf h

#print axioms leavesRest_check

end H2Forest
