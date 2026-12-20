import Collatz.Community.Ledger.ThreeRise76Core
import Collatz.Community.Ledger.ThreeRise76High

/-! Unchanged original MID05 certificate pieces. Source arithmetic and all original
authors retain credit. Split solely to fit the native900-second file limit. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CollatzConjecture.ThreeRise76
attribute [local irreducible] checkSlices checkTree
private theorem slice_13_14_3 : checkSlices 13 14 3=true := by decide +kernel

private theorem slice_13_17_3 : checkSlices 13 17 3=true := by decide +kernel

private theorem slice_13_20_4 : checkSlices 13 20 4=true := by decide +kernel

private theorem slice_13_24_4 : checkSlices 13 24 4=true := by decide +kernel

private theorem slice_13_28_5 : checkSlices 13 28 5=true := by decide +kernel

private theorem slice_13_33_7 : checkSlices 13 33 7=true := by decide +kernel

private theorem slice_13_40_13 : checkSlices 13 40 13=true := by decide +kernel

private theorem slice_13_53_23 : checkSlices 13 53 23=true := by decide +kernel

private theorem join_13_14_6 : checkSlices 13 14 6=true :=
  slices_append (p:=13) (lo:=14) (a:=3) (b:=3) slice_13_14_3 slice_13_17_3

private theorem join_13_20_8 : checkSlices 13 20 8=true :=
  slices_append (p:=13) (lo:=20) (a:=4) (b:=4) slice_13_20_4 slice_13_24_4

private theorem join_13_14_14 : checkSlices 13 14 14=true :=
  slices_append (p:=13) (lo:=14) (a:=6) (b:=8) join_13_14_6 join_13_20_8

private theorem join_13_28_12 : checkSlices 13 28 12=true :=
  slices_append (p:=13) (lo:=28) (a:=5) (b:=7) slice_13_28_5 slice_13_33_7

private theorem join_13_40_36 : checkSlices 13 40 36=true :=
  slices_append (p:=13) (lo:=40) (a:=13) (b:=23) slice_13_40_13 slice_13_53_23

private theorem join_13_28_48 : checkSlices 13 28 48=true :=
  slices_append (p:=13) (lo:=28) (a:=12) (b:=36) join_13_28_12 join_13_40_36

private theorem join_13_14_62 : checkSlices 13 14 62=true :=
  slices_append (p:=13) (lo:=14) (a:=14) (b:=48) join_13_14_14 join_13_28_48

theorem band_13 : checkTree arithmeticLeaf 3 13 [13]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_13_14_62

private theorem slice_14_15_3 : checkSlices 14 15 3=true := by decide +kernel

private theorem slice_14_18_3 : checkSlices 14 18 3=true := by decide +kernel

private theorem slice_14_21_4 : checkSlices 14 21 4=true := by decide +kernel

private theorem slice_14_25_5 : checkSlices 14 25 5=true := by decide +kernel

private theorem slice_14_30_6 : checkSlices 14 30 6=true := by decide +kernel

private theorem slice_14_36_9 : checkSlices 14 36 9=true := by decide +kernel

private theorem slice_14_45_31 : checkSlices 14 45 31=true := by decide +kernel

private theorem join_14_18_7 : checkSlices 14 18 7=true :=
  slices_append (p:=14) (lo:=18) (a:=3) (b:=4) slice_14_18_3 slice_14_21_4

private theorem join_14_15_10 : checkSlices 14 15 10=true :=
  slices_append (p:=14) (lo:=15) (a:=3) (b:=7) slice_14_15_3 join_14_18_7

private theorem join_14_25_11 : checkSlices 14 25 11=true :=
  slices_append (p:=14) (lo:=25) (a:=5) (b:=6) slice_14_25_5 slice_14_30_6

private theorem join_14_36_40 : checkSlices 14 36 40=true :=
  slices_append (p:=14) (lo:=36) (a:=9) (b:=31) slice_14_36_9 slice_14_45_31

private theorem join_14_25_51 : checkSlices 14 25 51=true :=
  slices_append (p:=14) (lo:=25) (a:=11) (b:=40) join_14_25_11 join_14_36_40

private theorem join_14_15_61 : checkSlices 14 15 61=true :=
  slices_append (p:=14) (lo:=15) (a:=10) (b:=51) join_14_15_10 join_14_25_51

theorem band_14 : checkTree arithmeticLeaf 3 14 [14]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_14_15_61

private theorem slice_15_16_3 : checkSlices 15 16 3=true := by decide +kernel

private theorem slice_15_19_3 : checkSlices 15 19 3=true := by decide +kernel

private theorem slice_15_22_4 : checkSlices 15 22 4=true := by decide +kernel

private theorem slice_15_26_5 : checkSlices 15 26 5=true := by decide +kernel

private theorem slice_15_31_6 : checkSlices 15 31 6=true := by decide +kernel

private theorem slice_15_37_10 : checkSlices 15 37 10=true := by decide +kernel

private theorem slice_15_47_29 : checkSlices 15 47 29=true := by decide +kernel

private theorem join_15_19_7 : checkSlices 15 19 7=true :=
  slices_append (p:=15) (lo:=19) (a:=3) (b:=4) slice_15_19_3 slice_15_22_4

private theorem join_15_16_10 : checkSlices 15 16 10=true :=
  slices_append (p:=15) (lo:=16) (a:=3) (b:=7) slice_15_16_3 join_15_19_7

private theorem join_15_26_11 : checkSlices 15 26 11=true :=
  slices_append (p:=15) (lo:=26) (a:=5) (b:=6) slice_15_26_5 slice_15_31_6

private theorem join_15_37_39 : checkSlices 15 37 39=true :=
  slices_append (p:=15) (lo:=37) (a:=10) (b:=29) slice_15_37_10 slice_15_47_29

private theorem join_15_26_50 : checkSlices 15 26 50=true :=
  slices_append (p:=15) (lo:=26) (a:=11) (b:=39) join_15_26_11 join_15_37_39

private theorem join_15_16_60 : checkSlices 15 16 60=true :=
  slices_append (p:=15) (lo:=16) (a:=10) (b:=50) join_15_16_10 join_15_26_50

theorem band_15 : checkTree arithmeticLeaf 3 15 [15]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_15_16_60

private theorem slice_16_17_3 : checkSlices 16 17 3=true := by decide +kernel

private theorem slice_16_20_4 : checkSlices 16 20 4=true := by decide +kernel

private theorem slice_16_24_4 : checkSlices 16 24 4=true := by decide +kernel

private theorem slice_16_28_5 : checkSlices 16 28 5=true := by decide +kernel

private theorem slice_16_33_7 : checkSlices 16 33 7=true := by decide +kernel

private theorem slice_16_40_13 : checkSlices 16 40 13=true := by decide +kernel

private theorem slice_16_53_23 : checkSlices 16 53 23=true := by decide +kernel

private theorem join_16_20_8 : checkSlices 16 20 8=true :=
  slices_append (p:=16) (lo:=20) (a:=4) (b:=4) slice_16_20_4 slice_16_24_4

private theorem join_16_17_11 : checkSlices 16 17 11=true :=
  slices_append (p:=16) (lo:=17) (a:=3) (b:=8) slice_16_17_3 join_16_20_8

private theorem join_16_28_12 : checkSlices 16 28 12=true :=
  slices_append (p:=16) (lo:=28) (a:=5) (b:=7) slice_16_28_5 slice_16_33_7

private theorem join_16_40_36 : checkSlices 16 40 36=true :=
  slices_append (p:=16) (lo:=40) (a:=13) (b:=23) slice_16_40_13 slice_16_53_23

private theorem join_16_28_48 : checkSlices 16 28 48=true :=
  slices_append (p:=16) (lo:=28) (a:=12) (b:=36) join_16_28_12 join_16_40_36

private theorem join_16_17_59 : checkSlices 16 17 59=true :=
  slices_append (p:=16) (lo:=17) (a:=11) (b:=48) join_16_17_11 join_16_28_48

theorem band_16 : checkTree arithmeticLeaf 3 16 [16]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_16_17_59

private theorem slice_17_18_3 : checkSlices 17 18 3=true := by decide +kernel

private theorem slice_17_21_4 : checkSlices 17 21 4=true := by decide +kernel

private theorem slice_17_25_5 : checkSlices 17 25 5=true := by decide +kernel

private theorem slice_17_30_6 : checkSlices 17 30 6=true := by decide +kernel

private theorem slice_17_36_9 : checkSlices 17 36 9=true := by decide +kernel

private theorem slice_17_45_31 : checkSlices 17 45 31=true := by decide +kernel

private theorem join_17_21_9 : checkSlices 17 21 9=true :=
  slices_append (p:=17) (lo:=21) (a:=4) (b:=5) slice_17_21_4 slice_17_25_5

private theorem join_17_18_12 : checkSlices 17 18 12=true :=
  slices_append (p:=17) (lo:=18) (a:=3) (b:=9) slice_17_18_3 join_17_21_9

private theorem join_17_36_40 : checkSlices 17 36 40=true :=
  slices_append (p:=17) (lo:=36) (a:=9) (b:=31) slice_17_36_9 slice_17_45_31

private theorem join_17_30_46 : checkSlices 17 30 46=true :=
  slices_append (p:=17) (lo:=30) (a:=6) (b:=40) slice_17_30_6 join_17_36_40

private theorem join_17_18_58 : checkSlices 17 18 58=true :=
  slices_append (p:=17) (lo:=18) (a:=12) (b:=46) join_17_18_12 join_17_30_46

theorem band_17 : checkTree arithmeticLeaf 3 17 [17]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_17_18_58

private theorem slice_18_19_3 : checkSlices 18 19 3=true := by decide +kernel

private theorem slice_18_22_4 : checkSlices 18 22 4=true := by decide +kernel

private theorem slice_18_26_5 : checkSlices 18 26 5=true := by decide +kernel

private theorem slice_18_31_6 : checkSlices 18 31 6=true := by decide +kernel

private theorem slice_18_37_10 : checkSlices 18 37 10=true := by decide +kernel

private theorem slice_18_47_29 : checkSlices 18 47 29=true := by decide +kernel

private theorem join_18_22_9 : checkSlices 18 22 9=true :=
  slices_append (p:=18) (lo:=22) (a:=4) (b:=5) slice_18_22_4 slice_18_26_5

private theorem join_18_19_12 : checkSlices 18 19 12=true :=
  slices_append (p:=18) (lo:=19) (a:=3) (b:=9) slice_18_19_3 join_18_22_9

private theorem join_18_37_39 : checkSlices 18 37 39=true :=
  slices_append (p:=18) (lo:=37) (a:=10) (b:=29) slice_18_37_10 slice_18_47_29

private theorem join_18_31_45 : checkSlices 18 31 45=true :=
  slices_append (p:=18) (lo:=31) (a:=6) (b:=39) slice_18_31_6 join_18_37_39

private theorem join_18_19_57 : checkSlices 18 19 57=true :=
  slices_append (p:=18) (lo:=19) (a:=12) (b:=45) join_18_19_12 join_18_31_45

theorem band_18 : checkTree arithmeticLeaf 3 18 [18]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_18_19_57

private theorem slice_19_20_4 : checkSlices 19 20 4=true := by decide +kernel

private theorem slice_19_24_4 : checkSlices 19 24 4=true := by decide +kernel

private theorem slice_19_28_5 : checkSlices 19 28 5=true := by decide +kernel

private theorem slice_19_33_7 : checkSlices 19 33 7=true := by decide +kernel

private theorem slice_19_40_13 : checkSlices 19 40 13=true := by decide +kernel

private theorem slice_19_53_23 : checkSlices 19 53 23=true := by decide +kernel

private theorem join_19_24_9 : checkSlices 19 24 9=true :=
  slices_append (p:=19) (lo:=24) (a:=4) (b:=5) slice_19_24_4 slice_19_28_5

private theorem join_19_20_13 : checkSlices 19 20 13=true :=
  slices_append (p:=19) (lo:=20) (a:=4) (b:=9) slice_19_20_4 join_19_24_9

private theorem join_19_40_36 : checkSlices 19 40 36=true :=
  slices_append (p:=19) (lo:=40) (a:=13) (b:=23) slice_19_40_13 slice_19_53_23

private theorem join_19_33_43 : checkSlices 19 33 43=true :=
  slices_append (p:=19) (lo:=33) (a:=7) (b:=36) slice_19_33_7 join_19_40_36

private theorem join_19_20_56 : checkSlices 19 20 56=true :=
  slices_append (p:=19) (lo:=20) (a:=13) (b:=43) join_19_20_13 join_19_33_43

theorem band_19 : checkTree arithmeticLeaf 3 19 [19]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_19_20_56

private theorem slice_20_21_4 : checkSlices 20 21 4=true := by decide +kernel

private theorem slice_20_25_5 : checkSlices 20 25 5=true := by decide +kernel

private theorem slice_20_30_6 : checkSlices 20 30 6=true := by decide +kernel

private theorem slice_20_36_9 : checkSlices 20 36 9=true := by decide +kernel

private theorem slice_20_45_31 : checkSlices 20 45 31=true := by decide +kernel

private theorem join_20_21_9 : checkSlices 20 21 9=true :=
  slices_append (p:=20) (lo:=21) (a:=4) (b:=5) slice_20_21_4 slice_20_25_5

private theorem join_20_36_40 : checkSlices 20 36 40=true :=
  slices_append (p:=20) (lo:=36) (a:=9) (b:=31) slice_20_36_9 slice_20_45_31

private theorem join_20_30_46 : checkSlices 20 30 46=true :=
  slices_append (p:=20) (lo:=30) (a:=6) (b:=40) slice_20_30_6 join_20_36_40

private theorem join_20_21_55 : checkSlices 20 21 55=true :=
  slices_append (p:=20) (lo:=21) (a:=9) (b:=46) join_20_21_9 join_20_30_46

theorem band_20 : checkTree arithmeticLeaf 3 20 [20]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_20_21_55

private theorem slice_21_22_4 : checkSlices 21 22 4=true := by decide +kernel

private theorem slice_21_26_5 : checkSlices 21 26 5=true := by decide +kernel

private theorem slice_21_31_6 : checkSlices 21 31 6=true := by decide +kernel

private theorem slice_21_37_10 : checkSlices 21 37 10=true := by decide +kernel

private theorem slice_21_47_29 : checkSlices 21 47 29=true := by decide +kernel

private theorem join_21_22_9 : checkSlices 21 22 9=true :=
  slices_append (p:=21) (lo:=22) (a:=4) (b:=5) slice_21_22_4 slice_21_26_5

private theorem join_21_37_39 : checkSlices 21 37 39=true :=
  slices_append (p:=21) (lo:=37) (a:=10) (b:=29) slice_21_37_10 slice_21_47_29

private theorem join_21_31_45 : checkSlices 21 31 45=true :=
  slices_append (p:=21) (lo:=31) (a:=6) (b:=39) slice_21_31_6 join_21_37_39

private theorem join_21_22_54 : checkSlices 21 22 54=true :=
  slices_append (p:=21) (lo:=22) (a:=9) (b:=45) join_21_22_9 join_21_31_45

theorem band_21 : checkTree arithmeticLeaf 3 21 [21]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_21_22_54

private theorem slice_22_23_4 : checkSlices 22 23 4=true := by decide +kernel

private theorem slice_22_27_5 : checkSlices 22 27 5=true := by decide +kernel

private theorem slice_22_32_7 : checkSlices 22 32 7=true := by decide +kernel

private theorem slice_22_39_12 : checkSlices 22 39 12=true := by decide +kernel

private theorem slice_22_51_25 : checkSlices 22 51 25=true := by decide +kernel

private theorem join_22_23_9 : checkSlices 22 23 9=true :=
  slices_append (p:=22) (lo:=23) (a:=4) (b:=5) slice_22_23_4 slice_22_27_5

private theorem join_22_39_37 : checkSlices 22 39 37=true :=
  slices_append (p:=22) (lo:=39) (a:=12) (b:=25) slice_22_39_12 slice_22_51_25

private theorem join_22_32_44 : checkSlices 22 32 44=true :=
  slices_append (p:=22) (lo:=32) (a:=7) (b:=37) slice_22_32_7 join_22_39_37

private theorem join_22_23_53 : checkSlices 22 23 53=true :=
  slices_append (p:=22) (lo:=23) (a:=9) (b:=44) join_22_23_9 join_22_32_44

theorem band_22 : checkTree arithmeticLeaf 3 22 [22]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_22_23_53

private theorem slice_23_24_4 : checkSlices 23 24 4=true := by decide +kernel

private theorem slice_23_28_5 : checkSlices 23 28 5=true := by decide +kernel

private theorem slice_23_33_7 : checkSlices 23 33 7=true := by decide +kernel

private theorem slice_23_40_13 : checkSlices 23 40 13=true := by decide +kernel

private theorem slice_23_53_23 : checkSlices 23 53 23=true := by decide +kernel

private theorem join_23_24_9 : checkSlices 23 24 9=true :=
  slices_append (p:=23) (lo:=24) (a:=4) (b:=5) slice_23_24_4 slice_23_28_5

private theorem join_23_40_36 : checkSlices 23 40 36=true :=
  slices_append (p:=23) (lo:=40) (a:=13) (b:=23) slice_23_40_13 slice_23_53_23

private theorem join_23_33_43 : checkSlices 23 33 43=true :=
  slices_append (p:=23) (lo:=33) (a:=7) (b:=36) slice_23_33_7 join_23_40_36

private theorem join_23_24_52 : checkSlices 23 24 52=true :=
  slices_append (p:=23) (lo:=24) (a:=9) (b:=43) join_23_24_9 join_23_33_43

theorem band_23 : checkTree arithmeticLeaf 3 23 [23]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_23_24_52

private theorem slice_24_25_5 : checkSlices 24 25 5=true := by decide +kernel

private theorem slice_24_30_6 : checkSlices 24 30 6=true := by decide +kernel

private theorem slice_24_36_9 : checkSlices 24 36 9=true := by decide +kernel

private theorem slice_24_45_31 : checkSlices 24 45 31=true := by decide +kernel

private theorem join_24_25_11 : checkSlices 24 25 11=true :=
  slices_append (p:=24) (lo:=25) (a:=5) (b:=6) slice_24_25_5 slice_24_30_6

private theorem join_24_36_40 : checkSlices 24 36 40=true :=
  slices_append (p:=24) (lo:=36) (a:=9) (b:=31) slice_24_36_9 slice_24_45_31

private theorem join_24_25_51 : checkSlices 24 25 51=true :=
  slices_append (p:=24) (lo:=25) (a:=11) (b:=40) join_24_25_11 join_24_36_40

theorem band_24 : checkTree arithmeticLeaf 3 24 [24]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_24_25_51


end CollatzConjecture.ThreeRise76
