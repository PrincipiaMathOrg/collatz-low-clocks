import Collatz.Community.Ledger.Row314B08RegisteredNetwork
import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal

namespace CollatzConjecture.Row314B08Network539

open Axis36OddGate (Agree B)
open Axis36ReturnPrice (buyer)
open Row314B08RegisteredNetwork (Path gate face named contact)
open Row314VolunteerAffineByteReplay (replay)
open Row314B08GateFourInterior (BuyerExclusion)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- The four registered edges of the Architect's independently replayed control. -/
def row (k : ℕ) := 539+16384*k

private theorem form4 (k : ℕ) : buyer (row k) = 4505125272276754+136796838681378816*k := by
  change 223732944658+130459631616*(35+64*(539+16384*k)) = _
  omega

private theorem form3 (k : ℕ) : face (gate 3) (row k) = 178181224147666+5410421842378752*k := by
  change 8848812754+5159780352*(35+64*(539+16384*k)) = _
  omega

private theorem form10 (k : ℕ) : face (gate 10) (row k) = 41714122891474+1266637395197952*k := by
  change 2071601362+1207959552*(35+64*(539+16384*k)) = _
  omega

private theorem form6 (k : ℕ) : face (gate 6) (row k) = 1126281318069394+34199209670344704*k := by
  change 55933236370+32614907904*(35+64*(539+16384*k)) = _
  omega

private theorem form5 (k : ℕ) : face (gate 5) (row k) = 140785164758674+4274901208793088*k := by
  change 6991654546+4076863488*(35+64*(539+16384*k)) = _
  omega

private theorem ordinary0 (k : ℕ) :
    Path (row k) (buyer (row k)) (9*face (gate 3) (row k)-1) := by
  rw [form4 k,
      form3 k,
      show 9*(178181224147666+5410421842378752*k)-1 = 1603631017328993+48693796581408768*k by omega]
  exact contact (v := row k)
    (by decide +kernel : replay 49 4505125272276754 136796838681378816 = some (61025445933587,1853020188851841))
    (by decide +kernel : replay 38 1603631017328993 48693796581408768 = some (61025445933587,1853020188851841)) k

private theorem ordinary1 (k : ℕ) :
    Path (row k) (face (gate 3) (row k)) (face (gate 10) (row k)) := by
  rw [form3 k,
      form10 k]
  exact contact (v := row k)
    (by decide +kernel : replay 38 178181224147666 5410421842378752 = some (1033471286,31381059609))
    (by decide +kernel : replay 47 41714122891474 1266637395197952 = some (1033471286,31381059609)) k

private theorem ordinary2 (k : ℕ) :
    Path (row k) (9*face (gate 10) (row k)-1) (face (gate 6) (row k)) := by
  rw [form10 k,
      form6 k,
      show 9*(41714122891474+1266637395197952*k)-1 = 375427106023265+11399736556781568*k by omega]
  exact contact (v := row k)
    (by decide +kernel : replay 47 375427106023265 11399736556781568 = some (753400567084,22876792454961))
    (by decide +kernel : replay 47 1126281318069394 34199209670344704 = some (753400567084,22876792454961)) k

private theorem ordinary3 (k : ℕ) :
    Path (row k) (9*face (gate 6) (row k)-1) (9*face (gate 5) (row k)-1) := by
  rw [form6 k,
      form5 k,
      show 9*(1126281318069394+34199209670344704*k)-1 = 10136531862624545+307792887033102336*k by omega,
      show 9*(140785164758674+4274901208793088*k)-1 = 1267066482828065+38474110879137792*k by omega]
  exact contact (v := row k)
    (by decide +kernel : replay 47 10136531862624545 307792887033102336 = some (61025445933601,1853020188851841))
    (by decide +kernel : replay 44 1267066482828065 38474110879137792 = some (61025445933601,1853020188851841)) k

private theorem ordinary4 (k : ℕ) :
    Path (row k) (face (gate 5) (row k)) (9*buyer (row k)-1) := by
  rw [form5 k,
      form4 k,
      show 9*(4505125272276754+136796838681378816*k)-1 = 40546127450490785+1231171548132409344*k by omega]
  exact contact (v := row k)
    (by decide +kernel : replay 44 140785164758674 4274901208793088 = some (20341815311216,617673396283947))
    (by decide +kernel : replay 49 40546127450490785 1231171548132409344 = some (20341815311216,617673396283947)) k

theorem path (k : ℕ) : Path (row k) (buyer (row k)) (9*buyer (row k)-1) := by
  have g3 := named (v := row k) 3 (by decide) (row k)
    (by rw [form3 k,form4 k]; omega)
  have g10 := named (v := row k) 10 (by decide) (row k)
    (by rw [form10 k,form4 k]; omega)
  have g6 := named (v := row k) 6 (by decide) (row k)
    (by rw [form6 k,form4 k]; omega)
  have g5 := named (v := row k) 5 (by decide) (row k)
    (by rw [form5 k,form4 k]; omega)
  have through3 := (ordinary0 k).join g3.flip
  have through10 := (through3.join (ordinary1 k)).join g10
  have through6 := (through10.join (ordinary2 k)).join g6
  have through5 := (through6.join (ordinary3 k)).join g5.flip
  exact through5.join (ordinary4 k)

theorem original_of_path (excluded : BuyerExclusion) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer (row k))) : Agree P (buyer (row k)) :=
  Row314B08RegisteredNetwork.original (path k) excluded inv below

theorem original (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer (row k))) : Agree P (buyer (row k)) :=
  original_of_path Row314B08GateFourGraph.unmarked k inv below

#print axioms path
#print axioms original_of_path
#print axioms original
end CollatzConjecture.Row314B08Network539
