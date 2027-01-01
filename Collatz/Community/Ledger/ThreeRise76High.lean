import Collatz.Community.Ledger.ThreeRise76Core

/-! Unchanged original MID05 certificate pieces. Source arithmetic and all original
authors retain credit. Split solely to fit the native900-second file limit. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CollatzConjecture.ThreeRise76
attribute [local irreducible] checkSlices checkTree
private theorem slice_41_42_18 : checkSlices 41 42 18=true := by decide +kernel

private theorem slice_41_60_16 : checkSlices 41 60 16=true := by decide +kernel

private theorem join_41_42_34 : checkSlices 41 42 34=true :=
  slices_append (p:=41) (lo:=42) (a:=18) (b:=16) slice_41_42_18 slice_41_60_16

theorem band_41 : checkTree arithmeticLeaf 3 41 [41]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_41_42_34

private theorem slice_42_43_28 : checkSlices 42 43 28=true := by decide +kernel

private theorem slice_42_71_5 : checkSlices 42 71 5=true := by decide +kernel

private theorem join_42_43_33 : checkSlices 42 43 33=true :=
  slices_append (p:=42) (lo:=43) (a:=28) (b:=5) slice_42_43_28 slice_42_71_5

theorem band_42 : checkTree arithmeticLeaf 3 42 [42]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using join_42_43_33

private theorem slice_43_44_32 : checkSlices 43 44 32=true := by decide +kernel

theorem band_43 : checkTree arithmeticLeaf 3 43 [43]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_43_44_32

private theorem slice_44_45_31 : checkSlices 44 45 31=true := by decide +kernel

theorem band_44 : checkTree arithmeticLeaf 3 44 [44]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_44_45_31

private theorem slice_45_46_30 : checkSlices 45 46 30=true := by decide +kernel

theorem band_45 : checkTree arithmeticLeaf 3 45 [45]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_45_46_30

private theorem slice_46_47_29 : checkSlices 46 47 29=true := by decide +kernel

theorem band_46 : checkTree arithmeticLeaf 3 46 [46]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_46_47_29

private theorem slice_47_48_28 : checkSlices 47 48 28=true := by decide +kernel

theorem band_47 : checkTree arithmeticLeaf 3 47 [47]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_47_48_28

private theorem slice_48_49_27 : checkSlices 48 49 27=true := by decide +kernel

theorem band_48 : checkTree arithmeticLeaf 3 48 [48]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_48_49_27

private theorem slice_49_50_26 : checkSlices 49 50 26=true := by decide +kernel

theorem band_49 : checkTree arithmeticLeaf 3 49 [49]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_49_50_26

private theorem slice_50_51_25 : checkSlices 50 51 25=true := by decide +kernel

theorem band_50 : checkTree arithmeticLeaf 3 50 [50]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_50_51_25

private theorem slice_51_52_24 : checkSlices 51 52 24=true := by decide +kernel

theorem band_51 : checkTree arithmeticLeaf 3 51 [51]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_51_52_24

private theorem slice_52_53_23 : checkSlices 52 53 23=true := by decide +kernel

theorem band_52 : checkTree arithmeticLeaf 3 52 [52]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_52_53_23

private theorem slice_53_54_22 : checkSlices 53 54 22=true := by decide +kernel

theorem band_53 : checkTree arithmeticLeaf 3 53 [53]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_53_54_22

private theorem slice_54_55_21 : checkSlices 54 55 21=true := by decide +kernel

theorem band_54 : checkTree arithmeticLeaf 3 54 [54]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_54_55_21

private theorem slice_55_56_20 : checkSlices 55 56 20=true := by decide +kernel

theorem band_55 : checkTree arithmeticLeaf 3 55 [55]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_55_56_20

private theorem slice_56_57_19 : checkSlices 56 57 19=true := by decide +kernel

theorem band_56 : checkTree arithmeticLeaf 3 56 [56]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_56_57_19


end CollatzConjecture.ThreeRise76
