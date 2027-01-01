import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorSlice0

/-! # H23 catalogue page 01: `Span 2 3` (part lean-1d2c30b1aa6a)

Chunk 2 of `TriplingMersenneSupport.chunks` is certified by 25 literal drop certificates
(each of clock 21, so 525 ordinary clocks in total), already kernel-checked as
`OneFamilyKraftLiveSourceFloorSlices.chunk_2`. This page packages that chunk as the
one-chunk span `Span 2 3` of the `OneFamilyKraftLiveSourceFloorSplit` core. -/

namespace CollatzConjecture.OneFamilyKraftLiveSourceFloorPage01
open OneFamilyKraftLiveSourceFloorSplit (Span span_single)

theorem complete : Span 2 3 :=
  span_single OneFamilyKraftLiveSourceFloorSlices.chunk_2

#print axioms complete
end CollatzConjecture.OneFamilyKraftLiveSourceFloorPage01
