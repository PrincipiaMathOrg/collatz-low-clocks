/- R329 forest cover group 13 (z % 32 = 13):
   237 leaves in 5 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group13Part1
import Collatz.Community.Ledger.R329Group13Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup13 : List (Nat × Nat × List Int) :=
  leavesGlobal13_01 ++
  leavesGlobal13_02 ++
  leavesGlobal13_03 ++
  leavesGlobal13_04 ++
  leavesGlobal13_05

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie13 : CoverTrie :=
  (.node (.node (.node (.node (.leaf 13 512) (.node (.node (.node (.node (.leaf 269 8192) (.leaf 4365 8192)) (.node (.leaf 2317 8192) (.leaf 6413 8192))) (.leaf 1293 2048)) (.node (.leaf 781 2048) (.node (.node (.node (.leaf 1805 16384) (.leaf 9997 16384)) (.node (.node (.node (.leaf 5901 65536) (.leaf 38669 65536)) (.node (.node (.node (.leaf 22285 262144) (.leaf 153357 262144)) (.leaf 87821 131072)) (.node (.leaf 55053 131072) (.leaf 120589 131072)))) (.leaf 14093 16384))) (.node (.leaf 3853 8192) (.node (.node (.node (.node (.leaf 7949 131072) (.node (.node (.leaf 73485 524288) (.leaf 335629 524288)) (.node (.leaf 204557 524288) (.leaf 466701 524288)))) (.leaf 40717 65536)) (.node (.leaf 24333 65536) (.leaf 57101 65536))) (.node (.node (.node (.leaf 16141 131072) (.node (.leaf 81677 262144) (.node (.node (.node (.leaf 212749 2097152) (.leaf 1261325 2097152)) (.leaf 737037 1048576)) (.leaf 474893 524288)))) (.leaf 48909 65536)) (.leaf 32525 32768)))))))) (.node (.node (.leaf 141 1024) (.node (.node (.node (.node (.node (.leaf 653 32768) (.node (.node (.leaf 17037 131072) (.leaf 82573 131072)) (.leaf 49805 65536))) (.node (.node (.leaf 8845 65536) (.leaf 41613 65536)) (.node (.node (.leaf 25229 131072) (.leaf 90765 131072)) (.leaf 57997 65536)))) (.node (.node (.node (.node (.node (.leaf 4749 262144) (.leaf 135821 262144)) (.leaf 70285 131072)) (.node (.node (.leaf 37517 262144) (.node (.node (.node (.leaf 168589 2097152) (.node (.leaf 1217165 4194304) (.node (.leaf 3314317 8388608) (.leaf 7508621 8388608)))) (.leaf 692877 1048576)) (.leaf 430733 524288))) (.leaf 103053 131072))) (.node (.node (.leaf 21133 131072) (.node (.leaf 86669 262144) (.leaf 217741 262144))) (.leaf 53901 65536))) (.node (.leaf 12941 32768) (.leaf 29325 32768)))) (.node (.node (.leaf 2701 16384) (.leaf 10893 16384)) (.node (.node (.leaf 6797 32768) (.node (.leaf 23181 65536) (.node (.leaf 55949 131072) (.node (.node (.leaf 121485 524288) (.node (.node (.leaf 383629 2097152) (.leaf 1432205 2097152)) (.leaf 907917 1048576))) (.node (.leaf 252557 524288) (.leaf 514701 524288)))))) (.node (.node (.leaf 14989 65536) (.node (.leaf 47757 131072) (.leaf 113293 131072))) (.node (.node (.leaf 31373 131072) (.node (.node (.node (.node (.leaf 96909 2097152) (.leaf 1145485 2097152)) (.leaf 621197 1048576)) (.leaf 359053 524288)) (.leaf 227981 262144))) (.node (.leaf 64141 131072) (.node (.node (.leaf 129677 524288) (.node (.leaf 391821 1048576) (.node (.leaf 916109 2097152) (.leaf 1964685 2097152)))) (.node (.leaf 260749 524288) (.node (.leaf 522893 1048576) (.node (.node (.node (.leaf 1047181 8388608) (.leaf 5241485 8388608)) (.node (.leaf 3144333 8388608) (.leaf 7338637 8388608))) (.leaf 2095757 2097152))))))))))) (.node (.node (.node (.leaf 1677 16384) (.node (.leaf 9869 32768) (.leaf 26253 32768))) (.leaf 5773 8192)) (.node (.node (.node (.node (.leaf 3725 65536) (.leaf 36493 65536)) (.node (.node (.leaf 20109 131072) (.leaf 85645 131072)) (.node (.node (.leaf 52877 262144) (.leaf 183949 262144)) (.node (.leaf 118413 262144) (.node (.leaf 249485 524288) (.leaf 511629 524288)))))) (.leaf 11917 16384)) (.node (.leaf 7821 16384) (.node (.leaf 16013 32768) (.node (.node (.node (.node (.node (.leaf 32397 1048576) (.leaf 556685 1048576)) (.leaf 294541 524288)) (.node (.node (.leaf 163469 1048576) (.leaf 687757 1048576)) (.leaf 425613 524288))) (.node (.node (.node (.node (.leaf 97933 2097152) (.node (.leaf 1146509 4194304) (.leaf 3243661 4194304))) (.leaf 622221 1048576)) (.leaf 360077 524288)) (.node (.node (.leaf 229005 1048576) (.leaf 753293 1048576)) (.node (.leaf 491149 1048576) (.leaf 1015437 1048576))))) (.leaf 65165 65536)))))))) (.node (.node (.node (.node (.leaf 397 8192) (.node (.leaf 4493 16384) (.leaf 12685 16384))) (.node (.leaf 2445 8192) (.node (.leaf 6541 16384) (.node (.leaf 14733 32768) (.leaf 31117 32768))))) (.node (.leaf 1421 4096) (.leaf 3469 4096))) (.node (.leaf 909 2048) (.node (.node (.leaf 1933 8192) (.node (.node (.leaf 6029 32768) (.leaf 22413 32768)) (.node (.leaf 14221 32768) (.node (.leaf 30605 65536) (.node (.node (.node (.leaf 63373 524288) (.node (.leaf 325517 1048576) (.leaf 849805 1048576))) (.leaf 194445 262144)) (.leaf 128909 131072)))))) (.leaf 3981 4096)))))) (.node (.leaf 77 256) (.node (.node (.leaf 205 1024) (.node (.leaf 717 2048) (.node (.leaf 1741 4096) (.node (.leaf 3789 8192) (.leaf 7885 8192))))) (.node (.node (.node (.leaf 461 4096) (.node (.leaf 2509 8192) (.node (.leaf 6605 16384) (.leaf 14797 16384)))) (.node (.node (.leaf 1485 8192) (.node (.leaf 5581 16384) (.leaf 13773 16384))) (.leaf 3533 4096))) (.node (.leaf 973 2048) (.leaf 1997 2048)))))) (.node (.leaf 45 128) (.node (.node (.node (.node (.node (.leaf 109 4096) (.node (.node (.leaf 2157 16384) (.node (.leaf 10349 32768) (.leaf 26733 32768))) (.node (.leaf 6253 16384) (.leaf 14445 16384)))) (.node (.node (.node (.node (.leaf 1133 32768) (.leaf 17517 32768)) (.leaf 9325 16384)) (.leaf 5229 8192)) (.leaf 3181 4096))) (.node (.node (.node (.node (.node (.leaf 621 32768) (.leaf 17005 32768)) (.node (.node (.leaf 8813 65536) (.node (.leaf 41581 131072) (.leaf 107117 131072))) (.leaf 25197 32768))) (.node (.node (.node (.leaf 4717 65536) (.node (.node (.leaf 37485 262144) (.leaf 168557 262144)) (.leaf 103021 131072))) (.leaf 21101 32768)) (.node (.leaf 12909 32768) (.leaf 29293 32768)))) (.node (.node (.leaf 2669 16384) (.leaf 10861 16384)) (.node (.leaf 6765 16384) (.leaf 14957 16384)))) (.node (.node (.node (.leaf 1645 16384) (.leaf 9837 16384)) (.node (.node (.leaf 5741 32768) (.node (.leaf 22125 65536) (.leaf 54893 65536))) (.node (.leaf 13933 32768) (.node (.leaf 30317 65536) (.leaf 63085 65536))))) (.node (.leaf 3693 8192) (.node (.leaf 7789 16384) (.leaf 15981 16384)))))) (.node (.node (.leaf 365 2048) (.node (.node (.node (.node (.node (.node (.leaf 1389 131072) (.leaf 66925 131072)) (.node (.leaf 34157 131072) (.node (.leaf 99693 262144) (.leaf 230765 262144)))) (.leaf 17773 32768)) (.node (.node (.leaf 9581 65536) (.node (.leaf 42349 131072) (.node (.node (.leaf 107885 524288) (.leaf 370029 524288)) (.leaf 238957 262144)))) (.leaf 25965 32768))) (.leaf 5485 8192)) (.node (.node (.leaf 3437 16384) (.leaf 11629 16384)) (.node (.node (.leaf 7533 32768) (.leaf 23917 32768)) (.leaf 15725 16384))))) (.node (.node (.node (.node (.leaf 877 16384) (.node (.node (.node (.leaf 9069 131072) (.leaf 74605 131072)) (.leaf 41837 65536)) (.leaf 25453 32768))) (.node (.node (.leaf 4973 32768) (.leaf 21357 32768)) (.leaf 13165 16384))) (.leaf 2925 4096)) (.node (.node (.node (.leaf 1901 16384) (.leaf 10093 16384)) (.node (.leaf 5997 16384) (.leaf 14189 16384))) (.node (.leaf 3949 8192) (.leaf 8045 8192)))))) (.leaf 237 256))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check13 : coverTrie13.check 13 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie13_cylinders :
    coverTrie13.cylinders =
      leavesGroup13.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup13_shape :
    (leavesGroup13.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup13, leavesGlobal13_01, leavesGlobal13_02, leavesGlobal13_03, leavesGlobal13_04, leavesGlobal13_05, List.all_append,
    leavesGlobal_shape_of leavesChunk13_01_shape.2 table13_01_shape,
    leavesGlobal_shape_of leavesChunk13_02_shape.2 table13_02_shape,
    leavesGlobal_shape_of leavesChunk13_03_shape.2 table13_03_shape,
    leavesGlobal_shape_of leavesChunk13_04_shape.2 table13_04_shape,
    leavesGlobal_shape_of leavesChunk13_05_shape.2 table13_05_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global13 :
    (leavesGroup13.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup13, List.all_append,
    leavesGlobal13_01_all endsAt endsAt_natAbs table13_01_endsAt,
    leavesGlobal13_02_all endsAt endsAt_natAbs table13_02_endsAt,
    leavesGlobal13_03_all endsAt endsAt_natAbs table13_03_endsAt,
    leavesGlobal13_04_all endsAt endsAt_natAbs table13_04_endsAt,
    leavesGlobal13_05_all endsAt endsAt_natAbs table13_05_endsAt, Bool.and_self]

theorem path_all_group13 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 13) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie13) (r := 13)
      (d := 5) (z := z) trie_check13 hz
  rw [coverTrie13_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup13_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global13
    (r, d, path) hleaf
  have hadm' : ∀ j ∈ path, ∃ f, endsAt j =
      (runFull 128 f, runFull 128 (up f)) ∧ HelperAdm V W f := by
    intro j hj
    have hjshape := List.all_eq_true.mp hshape.2 j hj
    simp only [decide_eq_true_eq] at hjshape
    exact ⟨helperAt j, rfl,
      helperOK_of_mem (helperAt_mem hjshape),
      helperAt_endsOdd hjshape,
      hadm (helperAt j) (helperAt_mem hjshape)⟩
  have hmod : z % 2 ^ d = r := by
    have h1 : rp.1 = r := congrArg Prod.fst hleaf_eq.symm
    have h2 : rp.2 = 2 ^ d := congrArg Prod.snd hleaf_eq.symm
    rw [h2, h1] at hzrp
    exact hzrp
  have hz' : z = r + 2 ^ d * (z / 2 ^ d) := by
    have hdm := Nat.div_add_mod z (2 ^ d)
    omega
  rw [hz']
  exact leaf_sound_img hadm' hshape.1 hcheck (z / 2 ^ d)

#print axioms trie_check13
#print axioms coverTrie13_cylinders
#print axioms leavesGroup13_shape
#print axioms all_leaves_global13
#print axioms path_all_group13

end R329Forest
