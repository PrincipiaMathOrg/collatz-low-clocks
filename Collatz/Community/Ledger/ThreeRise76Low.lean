import Collatz.Community.Ledger.ThreeRise76Core
import Collatz.Community.Ledger.ThreeRise76High

/-! Unchanged original MID05 certificate pieces. Source arithmetic and all original
authors retain credit. Split solely to fit the native900-second file limit. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CollatzConjecture.ThreeRise76
attribute [local irreducible] checkSlices checkTree
private theorem slice_1_2_2 : checkSlices 1 2 2=true := by decide +kernel

private theorem slice_1_4_2 : checkSlices 1 4 2=true := by decide +kernel

private theorem slice_1_6_2 : checkSlices 1 6 2=true := by decide +kernel

private theorem slice_1_8_2 : checkSlices 1 8 2=true := by decide +kernel

private theorem slice_1_10_2 : checkSlices 1 10 2=true := by decide +kernel

private theorem slice_1_12_3 : checkSlices 1 12 3=true := by decide +kernel

private theorem slice_1_15_3 : checkSlices 1 15 3=true := by decide +kernel

private theorem slice_1_18_3 : checkSlices 1 18 3=true := by decide +kernel

private theorem slice_1_21_4 : checkSlices 1 21 4=true := by decide +kernel

private theorem slice_1_25_5 : checkSlices 1 25 5=true := by decide +kernel

private theorem slice_1_30_6 : checkSlices 1 30 6=true := by decide +kernel

private theorem slice_1_36_9 : checkSlices 1 36 9=true := by decide +kernel

private theorem slice_1_45_31 : checkSlices 1 45 31=true := by decide +kernel

private theorem join_1_4_4 : checkSlices 1 4 4=true :=
  slices_append (p:=1) (lo:=4) (a:=2) (b:=2) slice_1_4_2 slice_1_6_2

private theorem join_1_2_6 : checkSlices 1 2 6=true :=
  slices_append (p:=1) (lo:=2) (a:=2) (b:=4) slice_1_2_2 join_1_4_4

private theorem join_1_10_5 : checkSlices 1 10 5=true :=
  slices_append (p:=1) (lo:=10) (a:=2) (b:=3) slice_1_10_2 slice_1_12_3

private theorem join_1_8_7 : checkSlices 1 8 7=true :=
  slices_append (p:=1) (lo:=8) (a:=2) (b:=5) slice_1_8_2 join_1_10_5

private theorem join_1_2_13 : checkSlices 1 2 13=true :=
  slices_append (p:=1) (lo:=2) (a:=6) (b:=7) join_1_2_6 join_1_8_7

private theorem join_1_18_7 : checkSlices 1 18 7=true :=
  slices_append (p:=1) (lo:=18) (a:=3) (b:=4) slice_1_18_3 slice_1_21_4

private theorem join_1_15_10 : checkSlices 1 15 10=true :=
  slices_append (p:=1) (lo:=15) (a:=3) (b:=7) slice_1_15_3 join_1_18_7

private theorem join_1_25_11 : checkSlices 1 25 11=true :=
  slices_append (p:=1) (lo:=25) (a:=5) (b:=6) slice_1_25_5 slice_1_30_6

private theorem join_1_36_40 : checkSlices 1 36 40=true :=
  slices_append (p:=1) (lo:=36) (a:=9) (b:=31) slice_1_36_9 slice_1_45_31

private theorem join_1_25_51 : checkSlices 1 25 51=true :=
  slices_append (p:=1) (lo:=25) (a:=11) (b:=40) join_1_25_11 join_1_36_40

private theorem join_1_15_61 : checkSlices 1 15 61=true :=
  slices_append (p:=1) (lo:=15) (a:=10) (b:=51) join_1_15_10 join_1_25_51

private theorem join_1_2_74 : checkSlices 1 2 74=true :=
  slices_append (p:=1) (lo:=2) (a:=13) (b:=61) join_1_2_13 join_1_15_61

theorem band_1 : checkTree arithmeticLeaf 3 1 [1]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_1_2_74

private theorem slice_2_3_2 : checkSlices 2 3 2=true := by decide +kernel

private theorem slice_2_5_2 : checkSlices 2 5 2=true := by decide +kernel

private theorem slice_2_7_2 : checkSlices 2 7 2=true := by decide +kernel

private theorem slice_2_9_2 : checkSlices 2 9 2=true := by decide +kernel

private theorem slice_2_11_2 : checkSlices 2 11 2=true := by decide +kernel

private theorem slice_2_13_3 : checkSlices 2 13 3=true := by decide +kernel

private theorem slice_2_16_3 : checkSlices 2 16 3=true := by decide +kernel

private theorem slice_2_19_3 : checkSlices 2 19 3=true := by decide +kernel

private theorem slice_2_22_4 : checkSlices 2 22 4=true := by decide +kernel

private theorem slice_2_26_5 : checkSlices 2 26 5=true := by decide +kernel

private theorem slice_2_31_6 : checkSlices 2 31 6=true := by decide +kernel

private theorem slice_2_37_10 : checkSlices 2 37 10=true := by decide +kernel

private theorem slice_2_47_29 : checkSlices 2 47 29=true := by decide +kernel

private theorem join_2_5_4 : checkSlices 2 5 4=true :=
  slices_append (p:=2) (lo:=5) (a:=2) (b:=2) slice_2_5_2 slice_2_7_2

private theorem join_2_3_6 : checkSlices 2 3 6=true :=
  slices_append (p:=2) (lo:=3) (a:=2) (b:=4) slice_2_3_2 join_2_5_4

private theorem join_2_11_5 : checkSlices 2 11 5=true :=
  slices_append (p:=2) (lo:=11) (a:=2) (b:=3) slice_2_11_2 slice_2_13_3

private theorem join_2_9_7 : checkSlices 2 9 7=true :=
  slices_append (p:=2) (lo:=9) (a:=2) (b:=5) slice_2_9_2 join_2_11_5

private theorem join_2_3_13 : checkSlices 2 3 13=true :=
  slices_append (p:=2) (lo:=3) (a:=6) (b:=7) join_2_3_6 join_2_9_7

private theorem join_2_19_7 : checkSlices 2 19 7=true :=
  slices_append (p:=2) (lo:=19) (a:=3) (b:=4) slice_2_19_3 slice_2_22_4

private theorem join_2_16_10 : checkSlices 2 16 10=true :=
  slices_append (p:=2) (lo:=16) (a:=3) (b:=7) slice_2_16_3 join_2_19_7

private theorem join_2_26_11 : checkSlices 2 26 11=true :=
  slices_append (p:=2) (lo:=26) (a:=5) (b:=6) slice_2_26_5 slice_2_31_6

private theorem join_2_37_39 : checkSlices 2 37 39=true :=
  slices_append (p:=2) (lo:=37) (a:=10) (b:=29) slice_2_37_10 slice_2_47_29

private theorem join_2_26_50 : checkSlices 2 26 50=true :=
  slices_append (p:=2) (lo:=26) (a:=11) (b:=39) join_2_26_11 join_2_37_39

private theorem join_2_16_60 : checkSlices 2 16 60=true :=
  slices_append (p:=2) (lo:=16) (a:=10) (b:=50) join_2_16_10 join_2_26_50

private theorem join_2_3_73 : checkSlices 2 3 73=true :=
  slices_append (p:=2) (lo:=3) (a:=13) (b:=60) join_2_3_13 join_2_16_60

theorem band_2 : checkTree arithmeticLeaf 3 2 [2]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_2_3_73

private theorem slice_3_4_2 : checkSlices 3 4 2=true := by decide +kernel

private theorem slice_3_6_2 : checkSlices 3 6 2=true := by decide +kernel

private theorem slice_3_8_2 : checkSlices 3 8 2=true := by decide +kernel

private theorem slice_3_10_2 : checkSlices 3 10 2=true := by decide +kernel

private theorem slice_3_12_3 : checkSlices 3 12 3=true := by decide +kernel

private theorem slice_3_15_3 : checkSlices 3 15 3=true := by decide +kernel

private theorem slice_3_18_3 : checkSlices 3 18 3=true := by decide +kernel

private theorem slice_3_21_4 : checkSlices 3 21 4=true := by decide +kernel

private theorem slice_3_25_5 : checkSlices 3 25 5=true := by decide +kernel

private theorem slice_3_30_6 : checkSlices 3 30 6=true := by decide +kernel

private theorem slice_3_36_9 : checkSlices 3 36 9=true := by decide +kernel

private theorem slice_3_45_31 : checkSlices 3 45 31=true := by decide +kernel

private theorem join_3_6_4 : checkSlices 3 6 4=true :=
  slices_append (p:=3) (lo:=6) (a:=2) (b:=2) slice_3_6_2 slice_3_8_2

private theorem join_3_4_6 : checkSlices 3 4 6=true :=
  slices_append (p:=3) (lo:=4) (a:=2) (b:=4) slice_3_4_2 join_3_6_4

private theorem join_3_12_6 : checkSlices 3 12 6=true :=
  slices_append (p:=3) (lo:=12) (a:=3) (b:=3) slice_3_12_3 slice_3_15_3

private theorem join_3_10_8 : checkSlices 3 10 8=true :=
  slices_append (p:=3) (lo:=10) (a:=2) (b:=6) slice_3_10_2 join_3_12_6

private theorem join_3_4_14 : checkSlices 3 4 14=true :=
  slices_append (p:=3) (lo:=4) (a:=6) (b:=8) join_3_4_6 join_3_10_8

private theorem join_3_21_9 : checkSlices 3 21 9=true :=
  slices_append (p:=3) (lo:=21) (a:=4) (b:=5) slice_3_21_4 slice_3_25_5

private theorem join_3_18_12 : checkSlices 3 18 12=true :=
  slices_append (p:=3) (lo:=18) (a:=3) (b:=9) slice_3_18_3 join_3_21_9

private theorem join_3_36_40 : checkSlices 3 36 40=true :=
  slices_append (p:=3) (lo:=36) (a:=9) (b:=31) slice_3_36_9 slice_3_45_31

private theorem join_3_30_46 : checkSlices 3 30 46=true :=
  slices_append (p:=3) (lo:=30) (a:=6) (b:=40) slice_3_30_6 join_3_36_40

private theorem join_3_18_58 : checkSlices 3 18 58=true :=
  slices_append (p:=3) (lo:=18) (a:=12) (b:=46) join_3_18_12 join_3_30_46

private theorem join_3_4_72 : checkSlices 3 4 72=true :=
  slices_append (p:=3) (lo:=4) (a:=14) (b:=58) join_3_4_14 join_3_18_58

theorem band_3 : checkTree arithmeticLeaf 3 3 [3]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_3_4_72

private theorem slice_4_5_2 : checkSlices 4 5 2=true := by decide +kernel

private theorem slice_4_7_2 : checkSlices 4 7 2=true := by decide +kernel

private theorem slice_4_9_2 : checkSlices 4 9 2=true := by decide +kernel

private theorem slice_4_11_2 : checkSlices 4 11 2=true := by decide +kernel

private theorem slice_4_13_3 : checkSlices 4 13 3=true := by decide +kernel

private theorem slice_4_16_3 : checkSlices 4 16 3=true := by decide +kernel

private theorem slice_4_19_3 : checkSlices 4 19 3=true := by decide +kernel

private theorem slice_4_22_4 : checkSlices 4 22 4=true := by decide +kernel

private theorem slice_4_26_5 : checkSlices 4 26 5=true := by decide +kernel

private theorem slice_4_31_6 : checkSlices 4 31 6=true := by decide +kernel

private theorem slice_4_37_10 : checkSlices 4 37 10=true := by decide +kernel

private theorem slice_4_47_29 : checkSlices 4 47 29=true := by decide +kernel

private theorem join_4_7_4 : checkSlices 4 7 4=true :=
  slices_append (p:=4) (lo:=7) (a:=2) (b:=2) slice_4_7_2 slice_4_9_2

private theorem join_4_5_6 : checkSlices 4 5 6=true :=
  slices_append (p:=4) (lo:=5) (a:=2) (b:=4) slice_4_5_2 join_4_7_4

private theorem join_4_13_6 : checkSlices 4 13 6=true :=
  slices_append (p:=4) (lo:=13) (a:=3) (b:=3) slice_4_13_3 slice_4_16_3

private theorem join_4_11_8 : checkSlices 4 11 8=true :=
  slices_append (p:=4) (lo:=11) (a:=2) (b:=6) slice_4_11_2 join_4_13_6

private theorem join_4_5_14 : checkSlices 4 5 14=true :=
  slices_append (p:=4) (lo:=5) (a:=6) (b:=8) join_4_5_6 join_4_11_8

private theorem join_4_22_9 : checkSlices 4 22 9=true :=
  slices_append (p:=4) (lo:=22) (a:=4) (b:=5) slice_4_22_4 slice_4_26_5

private theorem join_4_19_12 : checkSlices 4 19 12=true :=
  slices_append (p:=4) (lo:=19) (a:=3) (b:=9) slice_4_19_3 join_4_22_9

private theorem join_4_37_39 : checkSlices 4 37 39=true :=
  slices_append (p:=4) (lo:=37) (a:=10) (b:=29) slice_4_37_10 slice_4_47_29

private theorem join_4_31_45 : checkSlices 4 31 45=true :=
  slices_append (p:=4) (lo:=31) (a:=6) (b:=39) slice_4_31_6 join_4_37_39

private theorem join_4_19_57 : checkSlices 4 19 57=true :=
  slices_append (p:=4) (lo:=19) (a:=12) (b:=45) join_4_19_12 join_4_31_45

private theorem join_4_5_71 : checkSlices 4 5 71=true :=
  slices_append (p:=4) (lo:=5) (a:=14) (b:=57) join_4_5_14 join_4_19_57

theorem band_4 : checkTree arithmeticLeaf 3 4 [4]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_4_5_71

private theorem slice_5_6_2 : checkSlices 5 6 2=true := by decide +kernel

private theorem slice_5_8_2 : checkSlices 5 8 2=true := by decide +kernel

private theorem slice_5_10_2 : checkSlices 5 10 2=true := by decide +kernel

private theorem slice_5_12_3 : checkSlices 5 12 3=true := by decide +kernel

private theorem slice_5_15_3 : checkSlices 5 15 3=true := by decide +kernel

private theorem slice_5_18_3 : checkSlices 5 18 3=true := by decide +kernel

private theorem slice_5_21_4 : checkSlices 5 21 4=true := by decide +kernel

private theorem slice_5_25_5 : checkSlices 5 25 5=true := by decide +kernel

private theorem slice_5_30_6 : checkSlices 5 30 6=true := by decide +kernel

private theorem slice_5_36_9 : checkSlices 5 36 9=true := by decide +kernel

private theorem slice_5_45_31 : checkSlices 5 45 31=true := by decide +kernel

private theorem join_5_6_4 : checkSlices 5 6 4=true :=
  slices_append (p:=5) (lo:=6) (a:=2) (b:=2) slice_5_6_2 slice_5_8_2

private theorem join_5_12_6 : checkSlices 5 12 6=true :=
  slices_append (p:=5) (lo:=12) (a:=3) (b:=3) slice_5_12_3 slice_5_15_3

private theorem join_5_10_8 : checkSlices 5 10 8=true :=
  slices_append (p:=5) (lo:=10) (a:=2) (b:=6) slice_5_10_2 join_5_12_6

private theorem join_5_6_12 : checkSlices 5 6 12=true :=
  slices_append (p:=5) (lo:=6) (a:=4) (b:=8) join_5_6_4 join_5_10_8

private theorem join_5_21_9 : checkSlices 5 21 9=true :=
  slices_append (p:=5) (lo:=21) (a:=4) (b:=5) slice_5_21_4 slice_5_25_5

private theorem join_5_18_12 : checkSlices 5 18 12=true :=
  slices_append (p:=5) (lo:=18) (a:=3) (b:=9) slice_5_18_3 join_5_21_9

private theorem join_5_36_40 : checkSlices 5 36 40=true :=
  slices_append (p:=5) (lo:=36) (a:=9) (b:=31) slice_5_36_9 slice_5_45_31

private theorem join_5_30_46 : checkSlices 5 30 46=true :=
  slices_append (p:=5) (lo:=30) (a:=6) (b:=40) slice_5_30_6 join_5_36_40

private theorem join_5_18_58 : checkSlices 5 18 58=true :=
  slices_append (p:=5) (lo:=18) (a:=12) (b:=46) join_5_18_12 join_5_30_46

private theorem join_5_6_70 : checkSlices 5 6 70=true :=
  slices_append (p:=5) (lo:=6) (a:=12) (b:=58) join_5_6_12 join_5_18_58

theorem band_5 : checkTree arithmeticLeaf 3 5 [5]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_5_6_70


end CollatzConjecture.ThreeRise76
