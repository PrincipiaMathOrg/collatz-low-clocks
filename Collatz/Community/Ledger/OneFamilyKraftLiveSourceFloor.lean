import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorSlice0
import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorSlice1
import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorSlice2
import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorSlice3
import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorSlice4
import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorSlice5

/-! # Every original live source over the complete Kraft pole (part lean-c60f6270955c)

The six slices give `Span 0 295` for `OneFamilyKraftLiveSourceFloorSplit`: 18451 rays are apart
from the 2^27 phase class, 368 carry a literal affine drop certificate (clock ≤ 35), and the
three survivors remain. `live_cases_of_span` then classifies every live original source, and
`source_floor` reads off the exact floor on the three survivor rays (tight on the third). -/

namespace CollatzConjecture.OneFamilyKraftLiveSourceFloor
open Function TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests)
open OneFamilyKraftLiveSourceFloorSplit (Span span_join live_cases_of_span)
open OneFamilyKraftLiveSourceFloorSlices

theorem span_all : Span 0 295 :=
  span_join (span_join (span_join (span_join (span_join span0 span1) span2) span3) span4) span5

theorem live_cases {q : RequestRay} (member : q∈paperRequests) {t k : ℕ}
    (address : parent q t=10+144*k) (phase : 2^23∣17+243*k)
    (alive : OneFamilyRetainedSource.live (source q t)) :
    q=⟨615,576,154,144⟩ ∨ q=⟨507903,497664,150490,147456⟩ ∨
      q=⟨561151,497664,1330138,1179648⟩ :=
  live_cases_of_span span_all member address phase alive

theorem source_floor {q : RequestRay} (member : q∈paperRequests) {t k : ℕ}
    (address : parent q t=10+144*k) (phase : 2^23∣17+243*k)
    (alive : OneFamilyRetainedSource.live (source q t)) :
    (17+243*k)/4-1 ≤ source q t := by
  rcases live_cases member address phase alive with rfl | rfl | rfl
  · change 154+144*t=10+144*k at address
    change (17+243*k)/4-1 ≤ 615+576*t
    omega
  · change 150490+147456*t=10+144*k at address
    change (17+243*k)/4-1 ≤ 507903+497664*t
    omega
  · change 1330138+1179648*t=10+144*k at address
    change (17+243*k)/4-1 ≤ 561151+497664*t
    omega

#print axioms span_all
#print axioms live_cases
#print axioms source_floor
end CollatzConjecture.OneFamilyKraftLiveSourceFloor
