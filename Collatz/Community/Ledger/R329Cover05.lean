/- R329 forest cover group 5 (z % 32 = 5):
   153 leaves in 4 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group05Part1
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup05 : List (Nat × Nat × List Int) :=
  leavesGlobal05_01 ++
  leavesGlobal05_02 ++
  leavesGlobal05_03 ++
  leavesGlobal05_04

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie05 : CoverTrie :=
  (.node (.node (.node (.node (.leaf 5 512) (.node (.node (.leaf 261 2048) (.leaf 1285 2048)) (.node (.leaf 773 2048) (.node (.node (.leaf 1797 8192) (.node (.leaf 5893 16384) (.leaf 14085 16384))) (.node (.leaf 3845 8192) (.leaf 7941 8192)))))) (.node (.node (.leaf 133 1024) (.leaf 645 1024)) (.leaf 389 512))) (.node (.node (.node (.leaf 69 1024) (.node (.leaf 581 2048) (.leaf 1605 2048))) (.node (.node (.node (.node (.leaf 325 8192) (.leaf 4421 8192)) (.leaf 2373 4096)) (.node (.node (.node (.node (.leaf 1349 32768) (.leaf 17733 32768)) (.node (.node (.leaf 9541 65536) (.node (.node (.leaf 42309 262144) (.leaf 173381 262144)) (.node (.leaf 107845 262144) (.node (.leaf 238917 524288) (.leaf 501061 524288))))) (.node (.leaf 25925 65536) (.leaf 58693 65536)))) (.leaf 5445 8192)) (.leaf 3397 4096))) (.leaf 837 1024))) (.node (.node (.node (.node (.leaf 197 4096) (.node (.leaf 2245 8192) (.leaf 6341 8192))) (.leaf 1221 2048)) (.leaf 709 1024)) (.node (.leaf 453 1024) (.node (.leaf 965 2048) (.leaf 1989 2048)))))) (.node (.node (.node (.node (.node (.node (.leaf 37 4096) (.node (.leaf 2085 8192) (.leaf 6181 8192))) (.leaf 1061 2048)) (.node (.node (.node (.node (.leaf 549 16384) (.leaf 8741 16384)) (.node (.leaf 4645 16384) (.node (.node (.leaf 12837 65536) (.node (.leaf 45605 131072) (.leaf 111141 131072))) (.node (.leaf 29221 65536) (.leaf 61989 65536))))) (.leaf 2597 4096)) (.leaf 1573 2048))) (.node (.node (.node (.node (.node (.leaf 293 16384) (.leaf 8485 16384)) (.leaf 4389 8192)) (.leaf 2341 4096)) (.node (.node (.leaf 1317 8192) (.leaf 5413 8192)) (.leaf 3365 4096))) (.node (.leaf 805 2048) (.node (.node (.node (.node (.leaf 1829 32768) (.leaf 18213 32768)) (.leaf 10021 16384)) (.leaf 5925 8192)) (.node (.node (.node (.leaf 3877 32768) (.node (.node (.leaf 20261 131072) (.leaf 85797 131072)) (.leaf 53029 65536))) (.node (.leaf 12069 32768) (.leaf 28453 32768))) (.node (.node (.node (.node (.leaf 7973 131072) (.leaf 73509 131072)) (.leaf 40741 65536)) (.node (.leaf 24357 65536) (.leaf 57125 65536))) (.leaf 16165 16384))))))) (.node (.node (.leaf 165 1024) (.node (.node (.node (.leaf 677 8192) (.leaf 4773 8192)) (.leaf 2725 4096)) (.node (.node (.node (.node (.node (.leaf 1701 65536) (.leaf 34469 65536)) (.leaf 18085 32768)) (.leaf 9893 16384)) (.node (.leaf 5797 16384) (.node (.leaf 13989 32768) (.leaf 30373 32768)))) (.node (.node (.leaf 3749 16384) (.leaf 11941 16384)) (.leaf 7845 8192))))) (.node (.node (.leaf 421 2048) (.leaf 1445 2048)) (.node (.node (.leaf 933 4096) (.leaf 2981 4096)) (.node (.leaf 1957 4096) (.node (.leaf 4005 8192) (.node (.node (.leaf 8101 32768) (.leaf 24485 32768)) (.leaf 16293 16384)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 101 16384) (.leaf 8293 16384)) (.leaf 4197 8192)) (.node (.leaf 2149 8192) (.leaf 6245 8192))) (.leaf 1125 2048)) (.node (.leaf 613 2048) (.node (.leaf 1637 4096) (.node (.node (.leaf 3685 16384) (.leaf 11877 16384)) (.leaf 7781 8192))))) (.node (.node (.node (.node (.node (.leaf 357 16384) (.leaf 8549 16384)) (.leaf 4453 8192)) (.node (.node (.node (.leaf 2405 32768) (.node (.leaf 18789 65536) (.leaf 51557 65536))) (.node (.node (.leaf 10597 65536) (.leaf 43365 65536)) (.leaf 26981 32768))) (.node (.leaf 6501 16384) (.leaf 14693 16384)))) (.node (.leaf 1381 4096) (.node (.node (.node (.leaf 3429 32768) (.node (.leaf 19813 65536) (.node (.leaf 52581 131072) (.leaf 118117 131072)))) (.leaf 11621 16384)) (.leaf 7525 8192)))) (.leaf 869 1024))) (.node (.node (.leaf 229 1024) (.leaf 741 1024)) (.node (.node (.node (.node (.leaf 485 8192) (.leaf 4581 8192)) (.node (.node (.leaf 2533 16384) (.leaf 10725 16384)) (.node (.node (.leaf 6629 32768) (.leaf 23013 32768)) (.node (.leaf 14821 32768) (.leaf 31205 32768))))) (.node (.leaf 1509 4096) (.node (.node (.leaf 3557 16384) (.leaf 11749 16384)) (.node (.leaf 7653 16384) (.leaf 15845 16384))))) (.node (.node (.node (.leaf 997 8192) (.leaf 5093 8192)) (.leaf 3045 4096)) (.node (.node (.leaf 2021 8192) (.node (.leaf 6117 16384) (.node (.leaf 14309 32768) (.leaf 30693 32768)))) (.leaf 4069 4096))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check05 : coverTrie05.check 5 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie05_cylinders :
    coverTrie05.cylinders =
      leavesGroup05.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup05_shape :
    (leavesGroup05.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup05, leavesGlobal05_01, leavesGlobal05_02, leavesGlobal05_03, leavesGlobal05_04, List.all_append,
    leavesGlobal_shape_of leavesChunk05_01_shape.2 table05_01_shape,
    leavesGlobal_shape_of leavesChunk05_02_shape.2 table05_02_shape,
    leavesGlobal_shape_of leavesChunk05_03_shape.2 table05_03_shape,
    leavesGlobal_shape_of leavesChunk05_04_shape.2 table05_04_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global05 :
    (leavesGroup05.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup05, List.all_append,
    leavesGlobal05_01_all endsAt endsAt_natAbs table05_01_endsAt,
    leavesGlobal05_02_all endsAt endsAt_natAbs table05_02_endsAt,
    leavesGlobal05_03_all endsAt endsAt_natAbs table05_03_endsAt,
    leavesGlobal05_04_all endsAt endsAt_natAbs table05_04_endsAt, Bool.and_self]

theorem path_all_group05 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 5) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie05) (r := 5)
      (d := 5) (z := z) trie_check05 hz
  rw [coverTrie05_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup05_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global05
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

#print axioms trie_check05
#print axioms coverTrie05_cylinders
#print axioms leavesGroup05_shape
#print axioms all_leaves_global05
#print axioms path_all_group05

end R329Forest
