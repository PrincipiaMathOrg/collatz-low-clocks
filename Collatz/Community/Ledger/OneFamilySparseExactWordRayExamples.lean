import Collatz.Community.Ledger.OneFamilySparseExactWordRayClient

namespace CollatzConjecture.OneFamilySparseExactWordRayExamples
open OneFamilySparseExactWordRays
open OneFamilySparseExactWordRayClient

private def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | h+1, n => (n%2 == 1)::bits h (n/2)

private def lower0 := bits 195 3762035800543701814726770741810571791083495023372463505407
private def upper0 := bits 198 212568789626201216258817303212999241328902601422097468096511

private theorem valid0 : Retained lower0 upper0 257283786803443349840522331854169623506961571224760904589530 := by decide +kernel
private theorem range0 : 257283786803443349840522331854169623506961571224760904589530 < start lower0 upper0 + period lower0 upper0 := by decide +kernel

theorem period0 : period lower0 upper0 = 3^137 := by decide +kernel

theorem first0 : Nat.find (show ∃ b, Retained lower0 upper0 b from ⟨_, valid0⟩) = 257283786803443349840522331854169623506961571224760904589530 :=
  checked_first _ _ valid0 range0

theorem all_buyers0 (B : ℕ) : Reading lower0 upper0 257283786803443349840522331854169623506961571224760904589530 B ↔ Retained lower0 upper0 B :=
  checked_reading _ _ valid0 range0 _

#print axioms first0
#print axioms all_buyers0

private def lower1 := bits 165 3503668864900746247378031166446312029954764701695
private def upper1 := bits 160 773320751619222245922611834465336060779534745599

private theorem valid1 : Retained lower1 upper1 553882228603359929776775422305107316762365365210 := by decide +kernel
private theorem range1 : 553882228603359929776775422305107316762365365210 < start lower1 upper1 + period lower1 upper1 := by decide +kernel

theorem period1 : period lower1 upper1 = 3^116 := by decide +kernel

theorem first1 : Nat.find (show ∃ b, Retained lower1 upper1 b from ⟨_, valid1⟩) = 553882228603359929776775422305107316762365365210 :=
  checked_first _ _ valid1 range1

theorem all_buyers1 (B : ℕ) : Reading lower1 upper1 553882228603359929776775422305107316762365365210 B ↔ Retained lower1 upper1 B :=
  checked_reading _ _ valid1 range1 _

#print axioms first1
#print axioms all_buyers1

end CollatzConjecture.OneFamilySparseExactWordRayExamples
