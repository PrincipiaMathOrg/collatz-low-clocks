import Collatz.Community.Ledger.ThreeRise76Core
import Collatz.Community.Ledger.ThreeRise76High

/-! Unchanged original MID05 certificate pieces. Source arithmetic and all original
authors retain credit. Split solely to fit the native900-second file limit. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CollatzConjecture.ThreeRise76
attribute [local irreducible] checkSlices checkTree
private theorem slice_6_7_2 : checkSlices 6 7 2=true := by decide +kernel

private theorem slice_6_9_2 : checkSlices 6 9 2=true := by decide +kernel

private theorem slice_6_11_2 : checkSlices 6 11 2=true := by decide +kernel

private theorem slice_6_13_3 : checkSlices 6 13 3=true := by decide +kernel

private theorem slice_6_16_3 : checkSlices 6 16 3=true := by decide +kernel

private theorem slice_6_19_3 : checkSlices 6 19 3=true := by decide +kernel

private theorem slice_6_22_4 : checkSlices 6 22 4=true := by decide +kernel

private theorem slice_6_26_5 : checkSlices 6 26 5=true := by decide +kernel

private theorem slice_6_31_6 : checkSlices 6 31 6=true := by decide +kernel

private theorem slice_6_37_10 : checkSlices 6 37 10=true := by decide +kernel

private theorem slice_6_47_29 : checkSlices 6 47 29=true := by decide +kernel

private theorem join_6_7_4 : checkSlices 6 7 4=true :=
  slices_append (p:=6) (lo:=7) (a:=2) (b:=2) slice_6_7_2 slice_6_9_2

private theorem join_6_13_6 : checkSlices 6 13 6=true :=
  slices_append (p:=6) (lo:=13) (a:=3) (b:=3) slice_6_13_3 slice_6_16_3

private theorem join_6_11_8 : checkSlices 6 11 8=true :=
  slices_append (p:=6) (lo:=11) (a:=2) (b:=6) slice_6_11_2 join_6_13_6

private theorem join_6_7_12 : checkSlices 6 7 12=true :=
  slices_append (p:=6) (lo:=7) (a:=4) (b:=8) join_6_7_4 join_6_11_8

private theorem join_6_22_9 : checkSlices 6 22 9=true :=
  slices_append (p:=6) (lo:=22) (a:=4) (b:=5) slice_6_22_4 slice_6_26_5

private theorem join_6_19_12 : checkSlices 6 19 12=true :=
  slices_append (p:=6) (lo:=19) (a:=3) (b:=9) slice_6_19_3 join_6_22_9

private theorem join_6_37_39 : checkSlices 6 37 39=true :=
  slices_append (p:=6) (lo:=37) (a:=10) (b:=29) slice_6_37_10 slice_6_47_29

private theorem join_6_31_45 : checkSlices 6 31 45=true :=
  slices_append (p:=6) (lo:=31) (a:=6) (b:=39) slice_6_31_6 join_6_37_39

private theorem join_6_19_57 : checkSlices 6 19 57=true :=
  slices_append (p:=6) (lo:=19) (a:=12) (b:=45) join_6_19_12 join_6_31_45

private theorem join_6_7_69 : checkSlices 6 7 69=true :=
  slices_append (p:=6) (lo:=7) (a:=12) (b:=57) join_6_7_12 join_6_19_57

theorem band_6 : checkTree arithmeticLeaf 3 6 [6]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_6_7_69

private theorem slice_7_8_2 : checkSlices 7 8 2=true := by decide +kernel

private theorem slice_7_10_2 : checkSlices 7 10 2=true := by decide +kernel

private theorem slice_7_12_3 : checkSlices 7 12 3=true := by decide +kernel

private theorem slice_7_15_3 : checkSlices 7 15 3=true := by decide +kernel

private theorem slice_7_18_3 : checkSlices 7 18 3=true := by decide +kernel

private theorem slice_7_21_4 : checkSlices 7 21 4=true := by decide +kernel

private theorem slice_7_25_5 : checkSlices 7 25 5=true := by decide +kernel

private theorem slice_7_30_6 : checkSlices 7 30 6=true := by decide +kernel

private theorem slice_7_36_9 : checkSlices 7 36 9=true := by decide +kernel

private theorem slice_7_45_31 : checkSlices 7 45 31=true := by decide +kernel

private theorem join_7_8_4 : checkSlices 7 8 4=true :=
  slices_append (p:=7) (lo:=8) (a:=2) (b:=2) slice_7_8_2 slice_7_10_2

private theorem join_7_15_6 : checkSlices 7 15 6=true :=
  slices_append (p:=7) (lo:=15) (a:=3) (b:=3) slice_7_15_3 slice_7_18_3

private theorem join_7_12_9 : checkSlices 7 12 9=true :=
  slices_append (p:=7) (lo:=12) (a:=3) (b:=6) slice_7_12_3 join_7_15_6

private theorem join_7_8_13 : checkSlices 7 8 13=true :=
  slices_append (p:=7) (lo:=8) (a:=4) (b:=9) join_7_8_4 join_7_12_9

private theorem join_7_21_9 : checkSlices 7 21 9=true :=
  slices_append (p:=7) (lo:=21) (a:=4) (b:=5) slice_7_21_4 slice_7_25_5

private theorem join_7_36_40 : checkSlices 7 36 40=true :=
  slices_append (p:=7) (lo:=36) (a:=9) (b:=31) slice_7_36_9 slice_7_45_31

private theorem join_7_30_46 : checkSlices 7 30 46=true :=
  slices_append (p:=7) (lo:=30) (a:=6) (b:=40) slice_7_30_6 join_7_36_40

private theorem join_7_21_55 : checkSlices 7 21 55=true :=
  slices_append (p:=7) (lo:=21) (a:=9) (b:=46) join_7_21_9 join_7_30_46

private theorem join_7_8_68 : checkSlices 7 8 68=true :=
  slices_append (p:=7) (lo:=8) (a:=13) (b:=55) join_7_8_13 join_7_21_55

theorem band_7 : checkTree arithmeticLeaf 3 7 [7]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_7_8_68

private theorem slice_8_9_2 : checkSlices 8 9 2=true := by decide +kernel

private theorem slice_8_11_2 : checkSlices 8 11 2=true := by decide +kernel

private theorem slice_8_13_3 : checkSlices 8 13 3=true := by decide +kernel

private theorem slice_8_16_3 : checkSlices 8 16 3=true := by decide +kernel

private theorem slice_8_19_3 : checkSlices 8 19 3=true := by decide +kernel

private theorem slice_8_22_4 : checkSlices 8 22 4=true := by decide +kernel

private theorem slice_8_26_5 : checkSlices 8 26 5=true := by decide +kernel

private theorem slice_8_31_6 : checkSlices 8 31 6=true := by decide +kernel

private theorem slice_8_37_10 : checkSlices 8 37 10=true := by decide +kernel

private theorem slice_8_47_29 : checkSlices 8 47 29=true := by decide +kernel

private theorem join_8_9_4 : checkSlices 8 9 4=true :=
  slices_append (p:=8) (lo:=9) (a:=2) (b:=2) slice_8_9_2 slice_8_11_2

private theorem join_8_16_6 : checkSlices 8 16 6=true :=
  slices_append (p:=8) (lo:=16) (a:=3) (b:=3) slice_8_16_3 slice_8_19_3

private theorem join_8_13_9 : checkSlices 8 13 9=true :=
  slices_append (p:=8) (lo:=13) (a:=3) (b:=6) slice_8_13_3 join_8_16_6

private theorem join_8_9_13 : checkSlices 8 9 13=true :=
  slices_append (p:=8) (lo:=9) (a:=4) (b:=9) join_8_9_4 join_8_13_9

private theorem join_8_22_9 : checkSlices 8 22 9=true :=
  slices_append (p:=8) (lo:=22) (a:=4) (b:=5) slice_8_22_4 slice_8_26_5

private theorem join_8_37_39 : checkSlices 8 37 39=true :=
  slices_append (p:=8) (lo:=37) (a:=10) (b:=29) slice_8_37_10 slice_8_47_29

private theorem join_8_31_45 : checkSlices 8 31 45=true :=
  slices_append (p:=8) (lo:=31) (a:=6) (b:=39) slice_8_31_6 join_8_37_39

private theorem join_8_22_54 : checkSlices 8 22 54=true :=
  slices_append (p:=8) (lo:=22) (a:=9) (b:=45) join_8_22_9 join_8_31_45

private theorem join_8_9_67 : checkSlices 8 9 67=true :=
  slices_append (p:=8) (lo:=9) (a:=13) (b:=54) join_8_9_13 join_8_22_54

theorem band_8 : checkTree arithmeticLeaf 3 8 [8]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_8_9_67

private theorem slice_9_10_2 : checkSlices 9 10 2=true := by decide +kernel

private theorem slice_9_12_3 : checkSlices 9 12 3=true := by decide +kernel

private theorem slice_9_15_3 : checkSlices 9 15 3=true := by decide +kernel

private theorem slice_9_18_3 : checkSlices 9 18 3=true := by decide +kernel

private theorem slice_9_21_4 : checkSlices 9 21 4=true := by decide +kernel

private theorem slice_9_25_5 : checkSlices 9 25 5=true := by decide +kernel

private theorem slice_9_30_6 : checkSlices 9 30 6=true := by decide +kernel

private theorem slice_9_36_9 : checkSlices 9 36 9=true := by decide +kernel

private theorem slice_9_45_31 : checkSlices 9 45 31=true := by decide +kernel

private theorem join_9_10_5 : checkSlices 9 10 5=true :=
  slices_append (p:=9) (lo:=10) (a:=2) (b:=3) slice_9_10_2 slice_9_12_3

private theorem join_9_15_6 : checkSlices 9 15 6=true :=
  slices_append (p:=9) (lo:=15) (a:=3) (b:=3) slice_9_15_3 slice_9_18_3

private theorem join_9_10_11 : checkSlices 9 10 11=true :=
  slices_append (p:=9) (lo:=10) (a:=5) (b:=6) join_9_10_5 join_9_15_6

private theorem join_9_21_9 : checkSlices 9 21 9=true :=
  slices_append (p:=9) (lo:=21) (a:=4) (b:=5) slice_9_21_4 slice_9_25_5

private theorem join_9_36_40 : checkSlices 9 36 40=true :=
  slices_append (p:=9) (lo:=36) (a:=9) (b:=31) slice_9_36_9 slice_9_45_31

private theorem join_9_30_46 : checkSlices 9 30 46=true :=
  slices_append (p:=9) (lo:=30) (a:=6) (b:=40) slice_9_30_6 join_9_36_40

private theorem join_9_21_55 : checkSlices 9 21 55=true :=
  slices_append (p:=9) (lo:=21) (a:=9) (b:=46) join_9_21_9 join_9_30_46

private theorem join_9_10_66 : checkSlices 9 10 66=true :=
  slices_append (p:=9) (lo:=10) (a:=11) (b:=55) join_9_10_11 join_9_21_55

theorem band_9 : checkTree arithmeticLeaf 3 9 [9]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_9_10_66

private theorem slice_10_11_2 : checkSlices 10 11 2=true := by decide +kernel

private theorem slice_10_13_3 : checkSlices 10 13 3=true := by decide +kernel

private theorem slice_10_16_3 : checkSlices 10 16 3=true := by decide +kernel

private theorem slice_10_19_3 : checkSlices 10 19 3=true := by decide +kernel

private theorem slice_10_22_4 : checkSlices 10 22 4=true := by decide +kernel

private theorem slice_10_26_5 : checkSlices 10 26 5=true := by decide +kernel

private theorem slice_10_31_6 : checkSlices 10 31 6=true := by decide +kernel

private theorem slice_10_37_10 : checkSlices 10 37 10=true := by decide +kernel

private theorem slice_10_47_29 : checkSlices 10 47 29=true := by decide +kernel

private theorem join_10_11_5 : checkSlices 10 11 5=true :=
  slices_append (p:=10) (lo:=11) (a:=2) (b:=3) slice_10_11_2 slice_10_13_3

private theorem join_10_16_6 : checkSlices 10 16 6=true :=
  slices_append (p:=10) (lo:=16) (a:=3) (b:=3) slice_10_16_3 slice_10_19_3

private theorem join_10_11_11 : checkSlices 10 11 11=true :=
  slices_append (p:=10) (lo:=11) (a:=5) (b:=6) join_10_11_5 join_10_16_6

private theorem join_10_22_9 : checkSlices 10 22 9=true :=
  slices_append (p:=10) (lo:=22) (a:=4) (b:=5) slice_10_22_4 slice_10_26_5

private theorem join_10_37_39 : checkSlices 10 37 39=true :=
  slices_append (p:=10) (lo:=37) (a:=10) (b:=29) slice_10_37_10 slice_10_47_29

private theorem join_10_31_45 : checkSlices 10 31 45=true :=
  slices_append (p:=10) (lo:=31) (a:=6) (b:=39) slice_10_31_6 join_10_37_39

private theorem join_10_22_54 : checkSlices 10 22 54=true :=
  slices_append (p:=10) (lo:=22) (a:=9) (b:=45) join_10_22_9 join_10_31_45

private theorem join_10_11_65 : checkSlices 10 11 65=true :=
  slices_append (p:=10) (lo:=11) (a:=11) (b:=54) join_10_11_11 join_10_22_54

theorem band_10 : checkTree arithmeticLeaf 3 10 [10]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_10_11_65

private theorem slice_11_12_3 : checkSlices 11 12 3=true := by decide +kernel

private theorem slice_11_15_3 : checkSlices 11 15 3=true := by decide +kernel

private theorem slice_11_18_3 : checkSlices 11 18 3=true := by decide +kernel

private theorem slice_11_21_4 : checkSlices 11 21 4=true := by decide +kernel

private theorem slice_11_25_5 : checkSlices 11 25 5=true := by decide +kernel

private theorem slice_11_30_6 : checkSlices 11 30 6=true := by decide +kernel

private theorem slice_11_36_9 : checkSlices 11 36 9=true := by decide +kernel

private theorem slice_11_45_31 : checkSlices 11 45 31=true := by decide +kernel

private theorem join_11_12_6 : checkSlices 11 12 6=true :=
  slices_append (p:=11) (lo:=12) (a:=3) (b:=3) slice_11_12_3 slice_11_15_3

private theorem join_11_18_7 : checkSlices 11 18 7=true :=
  slices_append (p:=11) (lo:=18) (a:=3) (b:=4) slice_11_18_3 slice_11_21_4

private theorem join_11_12_13 : checkSlices 11 12 13=true :=
  slices_append (p:=11) (lo:=12) (a:=6) (b:=7) join_11_12_6 join_11_18_7

private theorem join_11_25_11 : checkSlices 11 25 11=true :=
  slices_append (p:=11) (lo:=25) (a:=5) (b:=6) slice_11_25_5 slice_11_30_6

private theorem join_11_36_40 : checkSlices 11 36 40=true :=
  slices_append (p:=11) (lo:=36) (a:=9) (b:=31) slice_11_36_9 slice_11_45_31

private theorem join_11_25_51 : checkSlices 11 25 51=true :=
  slices_append (p:=11) (lo:=25) (a:=11) (b:=40) join_11_25_11 join_11_36_40

private theorem join_11_12_64 : checkSlices 11 12 64=true :=
  slices_append (p:=11) (lo:=12) (a:=13) (b:=51) join_11_12_13 join_11_25_51

theorem band_11 : checkTree arithmeticLeaf 3 11 [11]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_11_12_64

private theorem slice_12_13_3 : checkSlices 12 13 3=true := by decide +kernel

private theorem slice_12_16_3 : checkSlices 12 16 3=true := by decide +kernel

private theorem slice_12_19_3 : checkSlices 12 19 3=true := by decide +kernel

private theorem slice_12_22_4 : checkSlices 12 22 4=true := by decide +kernel

private theorem slice_12_26_5 : checkSlices 12 26 5=true := by decide +kernel

private theorem slice_12_31_6 : checkSlices 12 31 6=true := by decide +kernel

private theorem slice_12_37_10 : checkSlices 12 37 10=true := by decide +kernel

private theorem slice_12_47_29 : checkSlices 12 47 29=true := by decide +kernel

private theorem join_12_13_6 : checkSlices 12 13 6=true :=
  slices_append (p:=12) (lo:=13) (a:=3) (b:=3) slice_12_13_3 slice_12_16_3

private theorem join_12_19_7 : checkSlices 12 19 7=true :=
  slices_append (p:=12) (lo:=19) (a:=3) (b:=4) slice_12_19_3 slice_12_22_4

private theorem join_12_13_13 : checkSlices 12 13 13=true :=
  slices_append (p:=12) (lo:=13) (a:=6) (b:=7) join_12_13_6 join_12_19_7

private theorem join_12_26_11 : checkSlices 12 26 11=true :=
  slices_append (p:=12) (lo:=26) (a:=5) (b:=6) slice_12_26_5 slice_12_31_6

private theorem join_12_37_39 : checkSlices 12 37 39=true :=
  slices_append (p:=12) (lo:=37) (a:=10) (b:=29) slice_12_37_10 slice_12_47_29

private theorem join_12_26_50 : checkSlices 12 26 50=true :=
  slices_append (p:=12) (lo:=26) (a:=11) (b:=39) join_12_26_11 join_12_37_39

private theorem join_12_13_63 : checkSlices 12 13 63=true :=
  slices_append (p:=12) (lo:=13) (a:=13) (b:=50) join_12_13_13 join_12_26_50

theorem band_12 : checkTree arithmeticLeaf 3 12 [12]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_12_13_63


end CollatzConjecture.ThreeRise76
