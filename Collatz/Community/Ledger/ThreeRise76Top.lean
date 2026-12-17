import Collatz.Community.Ledger.ThreeRise76Core
import Collatz.Community.Ledger.ThreeRise76High

/-! Unchanged original MID05 certificate pieces. Source arithmetic and all original
authors retain credit. Split solely to fit the native900-second file limit. -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CollatzConjecture.ThreeRise76
attribute [local irreducible] checkSlices checkTree
private theorem slice_57_58_18 : checkSlices 57 58 18=true := by decide +kernel

theorem band_57 : checkTree arithmeticLeaf 3 57 [57]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_57_58_18

private theorem slice_58_59_17 : checkSlices 58 59 17=true := by decide +kernel

theorem band_58 : checkTree arithmeticLeaf 3 58 [58]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_58_59_17

private theorem slice_59_60_16 : checkSlices 59 60 16=true := by decide +kernel

theorem band_59 : checkTree arithmeticLeaf 3 59 [59]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_59_60_16

private theorem slice_60_61_15 : checkSlices 60 61 15=true := by decide +kernel

theorem band_60 : checkTree arithmeticLeaf 3 60 [60]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_60_61_15

private theorem slice_61_62_14 : checkSlices 61 62 14=true := by decide +kernel

theorem band_61 : checkTree arithmeticLeaf 3 61 [61]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_61_62_14

private theorem slice_62_63_13 : checkSlices 62 63 13=true := by decide +kernel

theorem band_62 : checkTree arithmeticLeaf 3 62 [62]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_62_63_13

private theorem slice_63_64_12 : checkSlices 63 64 12=true := by decide +kernel

theorem band_63 : checkTree arithmeticLeaf 3 63 [63]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_63_64_12

private theorem slice_64_65_11 : checkSlices 64 65 11=true := by decide +kernel

theorem band_64 : checkTree arithmeticLeaf 3 64 [64]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_64_65_11

private theorem slice_65_66_10 : checkSlices 65 66 10=true := by decide +kernel

theorem band_65 : checkTree arithmeticLeaf 3 65 [65]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_65_66_10

private theorem slice_66_67_9 : checkSlices 66 67 9=true := by decide +kernel

theorem band_66 : checkTree arithmeticLeaf 3 66 [66]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_66_67_9

private theorem slice_67_68_8 : checkSlices 67 68 8=true := by decide +kernel

theorem band_67 : checkTree arithmeticLeaf 3 67 [67]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_67_68_8

private theorem slice_68_69_7 : checkSlices 68 69 7=true := by decide +kernel

theorem band_68 : checkTree arithmeticLeaf 3 68 [68]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_68_69_7

private theorem slice_69_70_6 : checkSlices 69 70 6=true := by decide +kernel

theorem band_69 : checkTree arithmeticLeaf 3 69 [69]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_69_70_6

private theorem slice_70_71_5 : checkSlices 70 71 5=true := by decide +kernel

theorem band_70 : checkTree arithmeticLeaf 3 70 [70]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_70_71_5

private theorem slice_71_72_4 : checkSlices 71 72 4=true := by decide +kernel

theorem band_71 : checkTree arithmeticLeaf 3 71 [71]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_71_72_4

private theorem slice_72_73_3 : checkSlices 72 73 3=true := by decide +kernel

theorem band_72 : checkTree arithmeticLeaf 3 72 [72]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_72_73_3

private theorem slice_73_74_2 : checkSlices 73 74 2=true := by decide +kernel

theorem band_73 : checkTree arithmeticLeaf 3 73 [73]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_73_74_2

private theorem slice_74_75_1 : checkSlices 74 75 1=true := by decide +kernel

theorem band_74 : checkTree arithmeticLeaf 3 74 [74]=true := by
  rw [checkTree]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  simpa only [checkSlices,List.singleton_append] using slice_74_75_1

theorem band_75 : checkTree arithmeticLeaf 3 75 [75]=true := by decide +kernel


end CollatzConjecture.ThreeRise76
