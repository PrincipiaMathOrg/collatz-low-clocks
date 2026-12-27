import Collatz.Community.Ledger.DeepSliceOrbitChecker

namespace CollatzConjecture.DeepSlicePredChunk3

open CollatzConjecture.DeepSliceOrbitChecker

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem block0 : scan predBad 4096 500 20479 31104 33000 500 = true := by
  decide +kernel

private theorem block1 : scan predBad 4096 500 20479 31104 33500 500 = true := by
  decide +kernel

private theorem block2 : scan predBad 4096 500 20479 31104 34000 500 = true := by
  decide +kernel

private theorem block3 : scan predBad 4096 500 20479 31104 34500 500 = true := by
  decide +kernel

private theorem block4 : scan predBad 4096 500 20479 31104 35000 500 = true := by
  decide +kernel

#print axioms block4

private theorem block5 : scan predBad 4096 500 20479 31104 35500 500 = true := by
  decide +kernel

private theorem block6 : scan predBad 4096 500 20479 31104 36000 500 = true := by
  decide +kernel

private theorem block7 : scan predBad 4096 500 20479 31104 36500 500 = true := by
  decide +kernel

private theorem block8 : scan predBad 4096 500 20479 31104 37000 500 = true := by
  decide +kernel

private theorem block9 : scan predBad 4096 500 20479 31104 37500 500 = true := by
  decide +kernel

#print axioms block9

private theorem block10 : scan predBad 4096 500 20479 31104 38000 500 = true := by
  decide +kernel

private theorem block11 : scan predBad 4096 500 20479 31104 38500 500 = true := by
  decide +kernel

private theorem block12 : scan predBad 4096 500 20479 31104 39000 500 = true := by
  decide +kernel

private theorem block13 : scan predBad 4096 500 20479 31104 39500 500 = true := by
  decide +kernel

private theorem block14 : scan predBad 4096 500 20479 31104 40000 500 = true := by
  decide +kernel

#print axioms block14

private theorem block15 : scan predBad 4096 500 20479 31104 40500 500 = true := by
  decide +kernel

private theorem block16 : scan predBad 4096 500 20479 31104 41000 500 = true := by
  decide +kernel

private theorem block17 : scan predBad 4096 500 20479 31104 41500 500 = true := by
  decide +kernel

private theorem block18 : scan predBad 4096 500 20479 31104 42000 500 = true := by
  decide +kernel

private theorem block19 : scan predBad 4096 500 20479 31104 42500 500 = true := by
  decide +kernel

#print axioms block19

private theorem block20 : scan predBad 4096 500 20479 31104 43000 267 = true := by
  decide +kernel

private theorem combined20 : scan predBad 4096 500 20479 31104 43000 267 = true := block20

private theorem combined19 : scan predBad 4096 500 20479 31104 42500 767 = true :=
  scan_append 500 267 42500 block19 combined20

private theorem combined18 : scan predBad 4096 500 20479 31104 42000 1267 = true :=
  scan_append 500 767 42000 block18 combined19

private theorem combined17 : scan predBad 4096 500 20479 31104 41500 1767 = true :=
  scan_append 500 1267 41500 block17 combined18

private theorem combined16 : scan predBad 4096 500 20479 31104 41000 2267 = true :=
  scan_append 500 1767 41000 block16 combined17

private theorem combined15 : scan predBad 4096 500 20479 31104 40500 2767 = true :=
  scan_append 500 2267 40500 block15 combined16

private theorem combined14 : scan predBad 4096 500 20479 31104 40000 3267 = true :=
  scan_append 500 2767 40000 block14 combined15

private theorem combined13 : scan predBad 4096 500 20479 31104 39500 3767 = true :=
  scan_append 500 3267 39500 block13 combined14

private theorem combined12 : scan predBad 4096 500 20479 31104 39000 4267 = true :=
  scan_append 500 3767 39000 block12 combined13

private theorem combined11 : scan predBad 4096 500 20479 31104 38500 4767 = true :=
  scan_append 500 4267 38500 block11 combined12

private theorem combined10 : scan predBad 4096 500 20479 31104 38000 5267 = true :=
  scan_append 500 4767 38000 block10 combined11

private theorem combined9 : scan predBad 4096 500 20479 31104 37500 5767 = true :=
  scan_append 500 5267 37500 block9 combined10

private theorem combined8 : scan predBad 4096 500 20479 31104 37000 6267 = true :=
  scan_append 500 5767 37000 block8 combined9

private theorem combined7 : scan predBad 4096 500 20479 31104 36500 6767 = true :=
  scan_append 500 6267 36500 block7 combined8

private theorem combined6 : scan predBad 4096 500 20479 31104 36000 7267 = true :=
  scan_append 500 6767 36000 block6 combined7

private theorem combined5 : scan predBad 4096 500 20479 31104 35500 7767 = true :=
  scan_append 500 7267 35500 block5 combined6

private theorem combined4 : scan predBad 4096 500 20479 31104 35000 8267 = true :=
  scan_append 500 7767 35000 block4 combined5

private theorem combined3 : scan predBad 4096 500 20479 31104 34500 8767 = true :=
  scan_append 500 8267 34500 block3 combined4

private theorem combined2 : scan predBad 4096 500 20479 31104 34000 9267 = true :=
  scan_append 500 8767 34000 block2 combined3

private theorem combined1 : scan predBad 4096 500 20479 31104 33500 9767 = true :=
  scan_append 500 9267 33500 block1 combined2

private theorem combined0 : scan predBad 4096 500 20479 31104 33000 10267 = true :=
  scan_append 500 9767 33000 block0 combined1

theorem checked : scan predBad 4096 500 20479 31104 33000 10267 = true := combined0

#print axioms checked

end CollatzConjecture.DeepSlicePredChunk3
