import Collatz.Community.Ledger.DeepSliceOrbitChecker
import Collatz.Community.Ledger.DeepSliceMergeCheckpoint

namespace CollatzConjecture.DeepSliceMergeLow

open DeepSliceOrbitChecker

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block0 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 0 400 = true := by
  decide +kernel

private theorem block1 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 400 400 = true := by
  decide +kernel

private theorem block2 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 800 400 = true := by
  decide +kernel

private theorem block3 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 1200 400 = true := by
  decide +kernel

private theorem block4 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 1600 400 = true := by
  decide +kernel

#print axioms block4

private theorem block5 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 2000 400 = true := by
  decide +kernel

private theorem block6 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 2400 400 = true := by
  decide +kernel

private theorem block7 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 2800 400 = true := by
  decide +kernel

private theorem block8 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 3200 400 = true := by
  decide +kernel

private theorem block9 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 3600 400 = true := by
  decide +kernel

#print axioms block9

private theorem block10 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 4000 97 = true := by
  decide +kernel

private theorem rest10 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 4000 97 = true := block10

private theorem rest9 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 3600 497 = true :=
  scan_append 400 97 3600 block9 rest10

private theorem rest8 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 3200 897 = true :=
  scan_append 400 497 3200 block8 rest9

private theorem rest7 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 2800 1297 = true :=
  scan_append 400 897 2800 block7 rest8

private theorem rest6 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 2400 1697 = true :=
  scan_append 400 1297 2400 block6 rest7

private theorem rest5 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 2000 2097 = true :=
  scan_append 400 1697 2000 block5 rest6

private theorem rest4 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 1600 2497 = true :=
  scan_append 400 2097 1600 block4 rest5

private theorem rest3 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 1200 2897 = true :=
  scan_append 400 2497 1200 block3 rest4

private theorem rest2 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 800 3297 = true :=
  scan_append 400 2897 800 block2 rest3

private theorem rest1 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 400 3697 = true :=
  scan_append 400 3297 400 block1 rest2

private theorem rest0 : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 0 4097 = true :=
  scan_append 400 3697 0 block0 rest1

theorem checked : scan DeepSliceMergeCheckpoint.bad 1 500 0 1 0 4097 = true := rest0

#print axioms checked

end CollatzConjecture.DeepSliceMergeLow
