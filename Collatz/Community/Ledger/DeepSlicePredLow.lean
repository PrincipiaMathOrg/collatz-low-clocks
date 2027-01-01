import Collatz.Community.Ledger.DeepSliceOrbitChecker

namespace CollatzConjecture.DeepSlicePredLow

open CollatzConjecture.DeepSliceOrbitChecker

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block0 : scan predBad 1 500 0 1 0 500 = true := by
  decide +kernel

private theorem block1 : scan predBad 1 500 0 1 500 500 = true := by
  decide +kernel

private theorem block2 : scan predBad 1 500 0 1 1000 500 = true := by
  decide +kernel

private theorem block3 : scan predBad 1 500 0 1 1500 500 = true := by
  decide +kernel

private theorem block4 : scan predBad 1 500 0 1 2000 500 = true := by
  decide +kernel

#print axioms block4

private theorem block5 : scan predBad 1 500 0 1 2500 500 = true := by
  decide +kernel

private theorem block6 : scan predBad 1 500 0 1 3000 500 = true := by
  decide +kernel

private theorem block7 : scan predBad 1 500 0 1 3500 500 = true := by
  decide +kernel

private theorem block8 : scan predBad 1 500 0 1 4000 97 = true := by
  decide +kernel

private theorem combined8 : scan predBad 1 500 0 1 4000 97 = true := block8

private theorem combined7 : scan predBad 1 500 0 1 3500 597 = true :=
  scan_append 500 97 3500 block7 combined8

private theorem combined6 : scan predBad 1 500 0 1 3000 1097 = true :=
  scan_append 500 597 3000 block6 combined7

private theorem combined5 : scan predBad 1 500 0 1 2500 1597 = true :=
  scan_append 500 1097 2500 block5 combined6

private theorem combined4 : scan predBad 1 500 0 1 2000 2097 = true :=
  scan_append 500 1597 2000 block4 combined5

private theorem combined3 : scan predBad 1 500 0 1 1500 2597 = true :=
  scan_append 500 2097 1500 block3 combined4

private theorem combined2 : scan predBad 1 500 0 1 1000 3097 = true :=
  scan_append 500 2597 1000 block2 combined3

private theorem combined1 : scan predBad 1 500 0 1 500 3597 = true :=
  scan_append 500 3097 500 block1 combined2

private theorem combined0 : scan predBad 1 500 0 1 0 4097 = true :=
  scan_append 500 3597 0 block0 combined1

theorem lowScan : scan predBad 1 500 0 1 0 4097 = true := combined0

#print axioms lowScan

end CollatzConjecture.DeepSlicePredLow
