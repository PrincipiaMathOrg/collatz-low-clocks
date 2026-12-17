import Collatz.Community.Ledger.ThreeRise76Core
import Collatz.Community.Ledger.ThreeRise76High

/-! Unchanged original MID05 certificate pieces. Source arithmetic and all original
authors retain credit. Split solely to fit the native900-second file limit. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CollatzConjecture.ThreeRise76
attribute [local irreducible] checkSlices checkTree
private theorem slice_25_26_5 : checkSlices 25 26 5=true := by decide +kernel

private theorem slice_25_31_6 : checkSlices 25 31 6=true := by decide +kernel

private theorem slice_25_37_10 : checkSlices 25 37 10=true := by decide +kernel

private theorem slice_25_47_29 : checkSlices 25 47 29=true := by decide +kernel

private theorem join_25_26_11 : checkSlices 25 26 11=true :=
  slices_append (p:=25) (lo:=26) (a:=5) (b:=6) slice_25_26_5 slice_25_31_6

private theorem join_25_37_39 : checkSlices 25 37 39=true :=
  slices_append (p:=25) (lo:=37) (a:=10) (b:=29) slice_25_37_10 slice_25_47_29

private theorem join_25_26_50 : checkSlices 25 26 50=true :=
  slices_append (p:=25) (lo:=26) (a:=11) (b:=39) join_25_26_11 join_25_37_39

theorem band_25 : checkTree arithmeticLeaf 3 25 [25]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_25_26_50

private theorem slice_26_27_5 : checkSlices 26 27 5=true := by decide +kernel

private theorem slice_26_32_7 : checkSlices 26 32 7=true := by decide +kernel

private theorem slice_26_39_12 : checkSlices 26 39 12=true := by decide +kernel

private theorem slice_26_51_25 : checkSlices 26 51 25=true := by decide +kernel

private theorem join_26_27_12 : checkSlices 26 27 12=true :=
  slices_append (p:=26) (lo:=27) (a:=5) (b:=7) slice_26_27_5 slice_26_32_7

private theorem join_26_39_37 : checkSlices 26 39 37=true :=
  slices_append (p:=26) (lo:=39) (a:=12) (b:=25) slice_26_39_12 slice_26_51_25

private theorem join_26_27_49 : checkSlices 26 27 49=true :=
  slices_append (p:=26) (lo:=27) (a:=12) (b:=37) join_26_27_12 join_26_39_37

theorem band_26 : checkTree arithmeticLeaf 3 26 [26]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_26_27_49

private theorem slice_27_28_5 : checkSlices 27 28 5=true := by decide +kernel

private theorem slice_27_33_7 : checkSlices 27 33 7=true := by decide +kernel

private theorem slice_27_40_13 : checkSlices 27 40 13=true := by decide +kernel

private theorem slice_27_53_23 : checkSlices 27 53 23=true := by decide +kernel

private theorem join_27_28_12 : checkSlices 27 28 12=true :=
  slices_append (p:=27) (lo:=28) (a:=5) (b:=7) slice_27_28_5 slice_27_33_7

private theorem join_27_40_36 : checkSlices 27 40 36=true :=
  slices_append (p:=27) (lo:=40) (a:=13) (b:=23) slice_27_40_13 slice_27_53_23

private theorem join_27_28_48 : checkSlices 27 28 48=true :=
  slices_append (p:=27) (lo:=28) (a:=12) (b:=36) join_27_28_12 join_27_40_36

theorem band_27 : checkTree arithmeticLeaf 3 27 [27]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_27_28_48

private theorem slice_28_29_6 : checkSlices 28 29 6=true := by decide +kernel

private theorem slice_28_35_8 : checkSlices 28 35 8=true := by decide +kernel

private theorem slice_28_43_28 : checkSlices 28 43 28=true := by decide +kernel

private theorem slice_28_71_5 : checkSlices 28 71 5=true := by decide +kernel

private theorem join_28_29_14 : checkSlices 28 29 14=true :=
  slices_append (p:=28) (lo:=29) (a:=6) (b:=8) slice_28_29_6 slice_28_35_8

private theorem join_28_43_33 : checkSlices 28 43 33=true :=
  slices_append (p:=28) (lo:=43) (a:=28) (b:=5) slice_28_43_28 slice_28_71_5

private theorem join_28_29_47 : checkSlices 28 29 47=true :=
  slices_append (p:=28) (lo:=29) (a:=14) (b:=33) join_28_29_14 join_28_43_33

theorem band_28 : checkTree arithmeticLeaf 3 28 [28]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_28_29_47

private theorem slice_29_30_6 : checkSlices 29 30 6=true := by decide +kernel

private theorem slice_29_36_9 : checkSlices 29 36 9=true := by decide +kernel

private theorem slice_29_45_31 : checkSlices 29 45 31=true := by decide +kernel

private theorem join_29_36_40 : checkSlices 29 36 40=true :=
  slices_append (p:=29) (lo:=36) (a:=9) (b:=31) slice_29_36_9 slice_29_45_31

private theorem join_29_30_46 : checkSlices 29 30 46=true :=
  slices_append (p:=29) (lo:=30) (a:=6) (b:=40) slice_29_30_6 join_29_36_40

theorem band_29 : checkTree arithmeticLeaf 3 29 [29]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_29_30_46

private theorem slice_30_31_6 : checkSlices 30 31 6=true := by decide +kernel

private theorem slice_30_37_10 : checkSlices 30 37 10=true := by decide +kernel

private theorem slice_30_47_29 : checkSlices 30 47 29=true := by decide +kernel

private theorem join_30_37_39 : checkSlices 30 37 39=true :=
  slices_append (p:=30) (lo:=37) (a:=10) (b:=29) slice_30_37_10 slice_30_47_29

private theorem join_30_31_45 : checkSlices 30 31 45=true :=
  slices_append (p:=30) (lo:=31) (a:=6) (b:=39) slice_30_31_6 join_30_37_39

theorem band_30 : checkTree arithmeticLeaf 3 30 [30]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_30_31_45

private theorem slice_31_32_7 : checkSlices 31 32 7=true := by decide +kernel

private theorem slice_31_39_12 : checkSlices 31 39 12=true := by decide +kernel

private theorem slice_31_51_25 : checkSlices 31 51 25=true := by decide +kernel

private theorem join_31_39_37 : checkSlices 31 39 37=true :=
  slices_append (p:=31) (lo:=39) (a:=12) (b:=25) slice_31_39_12 slice_31_51_25

private theorem join_31_32_44 : checkSlices 31 32 44=true :=
  slices_append (p:=31) (lo:=32) (a:=7) (b:=37) slice_31_32_7 join_31_39_37

theorem band_31 : checkTree arithmeticLeaf 3 31 [31]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_31_32_44

private theorem slice_32_33_7 : checkSlices 32 33 7=true := by decide +kernel

private theorem slice_32_40_13 : checkSlices 32 40 13=true := by decide +kernel

private theorem slice_32_53_23 : checkSlices 32 53 23=true := by decide +kernel

private theorem join_32_40_36 : checkSlices 32 40 36=true :=
  slices_append (p:=32) (lo:=40) (a:=13) (b:=23) slice_32_40_13 slice_32_53_23

private theorem join_32_33_43 : checkSlices 32 33 43=true :=
  slices_append (p:=32) (lo:=33) (a:=7) (b:=36) slice_32_33_7 join_32_40_36

theorem band_32 : checkTree arithmeticLeaf 3 32 [32]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_32_33_43

private theorem slice_33_34_8 : checkSlices 33 34 8=true := by decide +kernel

private theorem slice_33_42_18 : checkSlices 33 42 18=true := by decide +kernel

private theorem slice_33_60_16 : checkSlices 33 60 16=true := by decide +kernel

private theorem join_33_42_34 : checkSlices 33 42 34=true :=
  slices_append (p:=33) (lo:=42) (a:=18) (b:=16) slice_33_42_18 slice_33_60_16

private theorem join_33_34_42 : checkSlices 33 34 42=true :=
  slices_append (p:=33) (lo:=34) (a:=8) (b:=34) slice_33_34_8 join_33_42_34

theorem band_33 : checkTree arithmeticLeaf 3 33 [33]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_33_34_42

private theorem slice_34_35_8 : checkSlices 34 35 8=true := by decide +kernel

private theorem slice_34_43_28 : checkSlices 34 43 28=true := by decide +kernel

private theorem slice_34_71_5 : checkSlices 34 71 5=true := by decide +kernel

private theorem join_34_43_33 : checkSlices 34 43 33=true :=
  slices_append (p:=34) (lo:=43) (a:=28) (b:=5) slice_34_43_28 slice_34_71_5

private theorem join_34_35_41 : checkSlices 34 35 41=true :=
  slices_append (p:=34) (lo:=35) (a:=8) (b:=33) slice_34_35_8 join_34_43_33

theorem band_34 : checkTree arithmeticLeaf 3 34 [34]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_34_35_41

private theorem slice_35_36_9 : checkSlices 35 36 9=true := by decide +kernel

private theorem slice_35_45_31 : checkSlices 35 45 31=true := by decide +kernel

private theorem join_35_36_40 : checkSlices 35 36 40=true :=
  slices_append (p:=35) (lo:=36) (a:=9) (b:=31) slice_35_36_9 slice_35_45_31

theorem band_35 : checkTree arithmeticLeaf 3 35 [35]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_35_36_40

private theorem slice_36_37_10 : checkSlices 36 37 10=true := by decide +kernel

private theorem slice_36_47_29 : checkSlices 36 47 29=true := by decide +kernel

private theorem join_36_37_39 : checkSlices 36 37 39=true :=
  slices_append (p:=36) (lo:=37) (a:=10) (b:=29) slice_36_37_10 slice_36_47_29

theorem band_36 : checkTree arithmeticLeaf 3 36 [36]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_36_37_39

private theorem slice_37_38_11 : checkSlices 37 38 11=true := by decide +kernel

private theorem slice_37_49_27 : checkSlices 37 49 27=true := by decide +kernel

private theorem join_37_38_38 : checkSlices 37 38 38=true :=
  slices_append (p:=37) (lo:=38) (a:=11) (b:=27) slice_37_38_11 slice_37_49_27

theorem band_37 : checkTree arithmeticLeaf 3 37 [37]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_37_38_38

private theorem slice_38_39_12 : checkSlices 38 39 12=true := by decide +kernel

private theorem slice_38_51_25 : checkSlices 38 51 25=true := by decide +kernel

private theorem join_38_39_37 : checkSlices 38 39 37=true :=
  slices_append (p:=38) (lo:=39) (a:=12) (b:=25) slice_38_39_12 slice_38_51_25

theorem band_38 : checkTree arithmeticLeaf 3 38 [38]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_38_39_37

private theorem slice_39_40_13 : checkSlices 39 40 13=true := by decide +kernel

private theorem slice_39_53_23 : checkSlices 39 53 23=true := by decide +kernel

private theorem join_39_40_36 : checkSlices 39 40 36=true :=
  slices_append (p:=39) (lo:=40) (a:=13) (b:=23) slice_39_40_13 slice_39_53_23

theorem band_39 : checkTree arithmeticLeaf 3 39 [39]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_39_40_36

private theorem slice_40_41_15 : checkSlices 40 41 15=true := by decide +kernel

private theorem slice_40_56_20 : checkSlices 40 56 20=true := by decide +kernel

private theorem join_40_41_35 : checkSlices 40 41 35=true :=
  slices_append (p:=40) (lo:=41) (a:=15) (b:=20) slice_40_41_15 slice_40_56_20

theorem band_40 : checkTree arithmeticLeaf 3 40 [40]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_40_41_35


end CollatzConjecture.ThreeRise76
