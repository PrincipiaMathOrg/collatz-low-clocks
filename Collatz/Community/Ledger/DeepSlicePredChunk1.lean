import Collatz.Community.Ledger.DeepSliceOrbitChecker

namespace CollatzConjecture.DeepSlicePredChunk1

open CollatzConjecture.DeepSliceOrbitChecker

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block0 : scan predBad 4096 500 20479 31104 11000 500 = true := by
  decide +kernel

private theorem block1 : scan predBad 4096 500 20479 31104 11500 500 = true := by
  decide +kernel

private theorem block2 : scan predBad 4096 500 20479 31104 12000 500 = true := by
  decide +kernel

private theorem block3 : scan predBad 4096 500 20479 31104 12500 500 = true := by
  decide +kernel

private theorem block4 : scan predBad 4096 500 20479 31104 13000 500 = true := by
  decide +kernel

#print axioms block4

private theorem block5 : scan predBad 4096 500 20479 31104 13500 500 = true := by
  decide +kernel

private theorem block6 : scan predBad 4096 500 20479 31104 14000 500 = true := by
  decide +kernel

private theorem block7 : scan predBad 4096 500 20479 31104 14500 500 = true := by
  decide +kernel

private theorem block8 : scan predBad 4096 500 20479 31104 15000 500 = true := by
  decide +kernel

private theorem block9 : scan predBad 4096 500 20479 31104 15500 500 = true := by
  decide +kernel

#print axioms block9

private theorem block10 : scan predBad 4096 500 20479 31104 16000 500 = true := by
  decide +kernel

private theorem block11 : scan predBad 4096 500 20479 31104 16500 500 = true := by
  decide +kernel

private theorem block12 : scan predBad 4096 500 20479 31104 17000 500 = true := by
  decide +kernel

private theorem block13 : scan predBad 4096 500 20479 31104 17500 500 = true := by
  decide +kernel

private theorem block14 : scan predBad 4096 500 20479 31104 18000 500 = true := by
  decide +kernel

#print axioms block14

private theorem block15 : scan predBad 4096 500 20479 31104 18500 500 = true := by
  decide +kernel

private theorem block16 : scan predBad 4096 500 20479 31104 19000 500 = true := by
  decide +kernel

private theorem block17 : scan predBad 4096 500 20479 31104 19500 500 = true := by
  decide +kernel

private theorem block18 : scan predBad 4096 500 20479 31104 20000 500 = true := by
  decide +kernel

private theorem block19 : scan predBad 4096 500 20479 31104 20500 500 = true := by
  decide +kernel

#print axioms block19

private theorem block20 : scan predBad 4096 500 20479 31104 21000 500 = true := by
  decide +kernel

private theorem block21 : scan predBad 4096 500 20479 31104 21500 500 = true := by
  decide +kernel

private theorem combined21 : scan predBad 4096 500 20479 31104 21500 500 = true := block21

private theorem combined20 : scan predBad 4096 500 20479 31104 21000 1000 = true :=
  scan_append 500 500 21000 block20 combined21

private theorem combined19 : scan predBad 4096 500 20479 31104 20500 1500 = true :=
  scan_append 500 1000 20500 block19 combined20

private theorem combined18 : scan predBad 4096 500 20479 31104 20000 2000 = true :=
  scan_append 500 1500 20000 block18 combined19

private theorem combined17 : scan predBad 4096 500 20479 31104 19500 2500 = true :=
  scan_append 500 2000 19500 block17 combined18

private theorem combined16 : scan predBad 4096 500 20479 31104 19000 3000 = true :=
  scan_append 500 2500 19000 block16 combined17

private theorem combined15 : scan predBad 4096 500 20479 31104 18500 3500 = true :=
  scan_append 500 3000 18500 block15 combined16

private theorem combined14 : scan predBad 4096 500 20479 31104 18000 4000 = true :=
  scan_append 500 3500 18000 block14 combined15

private theorem combined13 : scan predBad 4096 500 20479 31104 17500 4500 = true :=
  scan_append 500 4000 17500 block13 combined14

private theorem combined12 : scan predBad 4096 500 20479 31104 17000 5000 = true :=
  scan_append 500 4500 17000 block12 combined13

private theorem combined11 : scan predBad 4096 500 20479 31104 16500 5500 = true :=
  scan_append 500 5000 16500 block11 combined12

private theorem combined10 : scan predBad 4096 500 20479 31104 16000 6000 = true :=
  scan_append 500 5500 16000 block10 combined11

private theorem combined9 : scan predBad 4096 500 20479 31104 15500 6500 = true :=
  scan_append 500 6000 15500 block9 combined10

private theorem combined8 : scan predBad 4096 500 20479 31104 15000 7000 = true :=
  scan_append 500 6500 15000 block8 combined9

private theorem combined7 : scan predBad 4096 500 20479 31104 14500 7500 = true :=
  scan_append 500 7000 14500 block7 combined8

private theorem combined6 : scan predBad 4096 500 20479 31104 14000 8000 = true :=
  scan_append 500 7500 14000 block6 combined7

private theorem combined5 : scan predBad 4096 500 20479 31104 13500 8500 = true :=
  scan_append 500 8000 13500 block5 combined6

private theorem combined4 : scan predBad 4096 500 20479 31104 13000 9000 = true :=
  scan_append 500 8500 13000 block4 combined5

private theorem combined3 : scan predBad 4096 500 20479 31104 12500 9500 = true :=
  scan_append 500 9000 12500 block3 combined4

private theorem combined2 : scan predBad 4096 500 20479 31104 12000 10000 = true :=
  scan_append 500 9500 12000 block2 combined3

private theorem combined1 : scan predBad 4096 500 20479 31104 11500 10500 = true :=
  scan_append 500 10000 11500 block1 combined2

private theorem combined0 : scan predBad 4096 500 20479 31104 11000 11000 = true :=
  scan_append 500 10500 11000 block0 combined1

theorem checked : scan predBad 4096 500 20479 31104 11000 11000 = true := combined0

#print axioms checked

end CollatzConjecture.DeepSlicePredChunk1
