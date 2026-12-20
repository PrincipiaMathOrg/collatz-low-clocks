/- R329 forest cover group 9 (z % 32 = 9):
   277 leaves in 6 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group09Part1
import Collatz.Community.Ledger.R329Group09Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup09 : List (Nat × Nat × List Int) :=
  leavesGlobal09_01 ++
  leavesGlobal09_02 ++
  leavesGlobal09_03 ++
  leavesGlobal09_04 ++
  leavesGlobal09_05 ++
  leavesGlobal09_06

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie09 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 9 8192) (.node (.leaf 4105 16384) (.leaf 12297 16384))) (.node (.node (.node (.leaf 2057 32768) (.leaf 18441 32768)) (.leaf 10249 16384)) (.leaf 6153 8192))) (.leaf 1033 2048)) (.node (.node (.node (.node (.leaf 521 16384) (.leaf 8713 16384)) (.leaf 4617 8192)) (.leaf 2569 4096)) (.node (.leaf 1545 4096) (.node (.leaf 3593 8192) (.leaf 7689 8192))))) (.node (.node (.leaf 265 2048) (.leaf 1289 2048)) (.leaf 777 1024))) (.node (.node (.node (.node (.node (.leaf 137 8192) (.leaf 4233 8192)) (.leaf 2185 4096)) (.node (.node (.leaf 1161 8192) (.node (.leaf 5257 16384) (.node (.leaf 13449 32768) (.leaf 29833 32768)))) (.leaf 3209 4096))) (.node (.node (.leaf 649 4096) (.leaf 2697 4096)) (.leaf 1673 2048))) (.node (.node (.node (.leaf 393 4096) (.leaf 2441 4096)) (.node (.leaf 1417 4096) (.leaf 3465 4096))) (.node (.leaf 905 2048) (.node (.node (.leaf 1929 8192) (.node (.node (.leaf 6025 32768) (.leaf 22409 32768)) (.node (.node (.node (.node (.leaf 14217 262144) (.leaf 145289 262144)) (.leaf 79753 131072)) (.node (.leaf 46985 131072) (.leaf 112521 131072))) (.leaf 30601 32768)))) (.leaf 3977 4096)))))) (.node (.node (.node (.node (.node (.node (.leaf 73 8192) (.leaf 4169 8192)) (.node (.leaf 2121 8192) (.node (.node (.leaf 6217 32768) (.leaf 22601 32768)) (.leaf 14409 16384)))) (.node (.node (.leaf 1097 8192) (.node (.node (.leaf 5193 32768) (.leaf 21577 32768)) (.node (.node (.leaf 13385 65536) (.node (.leaf 46153 131072) (.leaf 111689 131072))) (.leaf 29769 32768)))) (.node (.leaf 3145 8192) (.node (.leaf 7241 16384) (.node (.node (.node (.leaf 15433 131072) (.leaf 80969 131072)) (.node (.node (.leaf 48201 262144) (.leaf 179273 262144)) (.leaf 113737 131072))) (.leaf 31817 32768)))))) (.node (.node (.leaf 585 4096) (.leaf 2633 4096)) (.node (.node (.leaf 1609 8192) (.leaf 5705 8192)) (.node (.leaf 3657 8192) (.leaf 7753 8192))))) (.node (.node (.node (.leaf 329 4096) (.node (.leaf 2377 8192) (.node (.node (.node (.node (.leaf 6473 131072) (.leaf 72009 131072)) (.leaf 39241 65536)) (.node (.leaf 22857 65536) (.node (.leaf 55625 131072) (.node (.leaf 121161 262144) (.leaf 252233 262144))))) (.leaf 14665 16384)))) (.node (.node (.leaf 1353 8192) (.node (.leaf 5449 16384) (.node (.leaf 13641 32768) (.node (.leaf 30025 65536) (.leaf 62793 65536))))) (.leaf 3401 4096))) (.node (.node (.node (.node (.node (.leaf 841 32768) (.node (.leaf 17225 65536) (.node (.leaf 49993 131072) (.leaf 115529 131072)))) (.leaf 9033 16384)) (.node (.leaf 4937 16384) (.leaf 13129 16384))) (.node (.leaf 2889 8192) (.node (.node (.node (.node (.leaf 6985 131072) (.leaf 72521 131072)) (.leaf 39753 65536)) (.node (.leaf 23369 65536) (.node (.leaf 56137 131072) (.leaf 121673 131072)))) (.node (.leaf 15177 32768) (.leaf 31561 32768))))) (.node (.node (.leaf 1865 8192) (.node (.node (.leaf 5961 32768) (.node (.node (.leaf 22345 131072) (.leaf 87881 131072)) (.leaf 55113 65536))) (.node (.leaf 14153 32768) (.leaf 30537 32768)))) (.node (.node (.node (.node (.node (.node (.leaf 3913 262144) (.leaf 134985 262144)) (.leaf 69449 131072)) (.leaf 36681 65536)) (.leaf 20297 32768)) (.node (.node (.node (.leaf 12105 131072) (.leaf 77641 131072)) (.leaf 44873 65536)) (.node (.leaf 28489 65536) (.node (.leaf 61257 131072) (.leaf 126793 131072))))) (.node (.node (.node (.leaf 8009 65536) (.leaf 40777 65536)) (.leaf 24393 32768)) (.leaf 16201 16384))))))) (.node (.node (.node (.node (.node (.node (.leaf 201 16384) (.node (.leaf 8393 32768) (.leaf 24777 32768))) (.leaf 4297 8192)) (.node (.leaf 2249 8192) (.node (.node (.leaf 6345 32768) (.node (.leaf 22729 65536) (.leaf 55497 65536))) (.node (.leaf 14537 32768) (.leaf 30921 32768))))) (.node (.node (.node (.node (.leaf 1225 32768) (.leaf 17609 32768)) (.leaf 9417 16384)) (.node (.node (.leaf 5321 32768) (.node (.node (.leaf 21705 131072) (.leaf 87241 131072)) (.leaf 54473 65536))) (.node (.leaf 13513 32768) (.leaf 29897 32768)))) (.node (.node (.leaf 3273 16384) (.leaf 11465 16384)) (.node (.node (.node (.node (.node (.node (.leaf 7369 524288) (.node (.leaf 269513 1048576) (.leaf 793801 1048576))) (.leaf 138441 262144)) (.node (.leaf 72905 262144) (.leaf 203977 262144))) (.leaf 40137 65536)) (.node (.node (.node (.leaf 23753 262144) (.leaf 154825 262144)) (.leaf 89289 131072)) (.leaf 56521 65536))) (.node (.leaf 15561 32768) (.leaf 31945 32768)))))) (.node (.node (.node (.node (.node (.leaf 713 32768) (.leaf 17097 32768)) (.node (.node (.leaf 8905 65536) (.leaf 41673 65536)) (.leaf 25289 32768))) (.node (.leaf 4809 16384) (.leaf 13001 16384))) (.leaf 2761 4096)) (.node (.node (.leaf 1737 8192) (.leaf 5833 8192)) (.node (.leaf 3785 8192) (.leaf 7881 8192))))) (.node (.node (.node (.node (.node (.leaf 457 16384) (.node (.leaf 8649 32768) (.leaf 25033 32768))) (.node (.node (.node (.leaf 4553 65536) (.node (.node (.node (.leaf 37321 524288) (.node (.leaf 299465 1048576) (.leaf 823753 1048576))) (.node (.leaf 168393 524288) (.leaf 430537 524288))) (.leaf 102857 131072))) (.leaf 20937 32768)) (.node (.node (.leaf 12745 65536) (.node (.leaf 45513 131072) (.leaf 111049 131072))) (.leaf 29129 32768)))) (.leaf 2505 4096)) (.leaf 1481 2048)) (.node (.node (.node (.leaf 969 8192) (.leaf 5065 8192)) (.leaf 3017 4096)) (.node (.node (.leaf 1993 8192) (.node (.leaf 6089 16384) (.leaf 14281 16384))) (.node (.node (.leaf 4041 16384) (.node (.node (.leaf 12233 65536) (.node (.node (.leaf 45001 262144) (.leaf 176073 262144)) (.leaf 110537 131072))) (.leaf 28617 32768))) (.leaf 8137 8192)))))))) (.node (.node (.node (.node (.node (.node (.leaf 41 4096) (.node (.leaf 2089 8192) (.leaf 6185 8192))) (.node (.leaf 1065 4096) (.node (.node (.node (.leaf 3113 32768) (.leaf 19497 32768)) (.leaf 11305 16384)) (.node (.leaf 7209 16384) (.leaf 15401 16384))))) (.node (.node (.leaf 553 4096) (.node (.leaf 2601 8192) (.node (.leaf 6697 16384) (.leaf 14889 16384)))) (.leaf 1577 2048))) (.node (.leaf 297 1024) (.node (.leaf 809 2048) (.leaf 1833 2048)))) (.node (.node (.node (.node (.leaf 169 4096) (.leaf 2217 4096)) (.node (.leaf 1193 4096) (.node (.leaf 3241 8192) (.leaf 7337 8192)))) (.node (.leaf 681 2048) (.leaf 1705 2048))) (.leaf 425 512))) (.node (.node (.node (.node (.node (.leaf 105 4096) (.leaf 2153 4096)) (.node (.leaf 1129 4096) (.node (.leaf 3177 8192) (.leaf 7273 8192)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 617 131072) (.leaf 66153 131072)) (.leaf 33385 65536)) (.node (.leaf 17001 65536) (.leaf 49769 65536))) (.node (.leaf 8809 32768) (.node (.node (.leaf 25193 131072) (.node (.leaf 90729 262144) (.leaf 221801 262144))) (.node (.leaf 57961 131072) (.leaf 123497 131072))))) (.leaf 4713 8192)) (.leaf 2665 4096)) (.leaf 1641 2048))) (.node (.leaf 361 1024) (.node (.leaf 873 2048) (.leaf 1897 2048)))) (.node (.node (.node (.node (.node (.node (.leaf 233 16384) (.leaf 8425 16384)) (.node (.leaf 4329 16384) (.leaf 12521 16384))) (.node (.leaf 2281 8192) (.node (.node (.leaf 6377 32768) (.leaf 22761 32768)) (.node (.leaf 14569 32768) (.leaf 30953 32768))))) (.node (.node (.node (.leaf 1257 16384) (.leaf 9449 16384)) (.node (.node (.leaf 5353 32768) (.leaf 21737 32768)) (.node (.node (.leaf 13545 65536) (.node (.node (.leaf 46313 262144) (.leaf 177385 262144)) (.leaf 111849 131072))) (.node (.leaf 29929 65536) (.leaf 62697 65536))))) (.leaf 3305 4096))) (.node (.node (.leaf 745 4096) (.leaf 2793 4096)) (.node (.node (.node (.leaf 1769 16384) (.leaf 9961 16384)) (.node (.leaf 5865 16384) (.node (.leaf 14057 32768) (.leaf 30441 32768)))) (.leaf 3817 4096)))) (.leaf 489 512)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check09 : coverTrie09.check 9 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie09_cylinders :
    coverTrie09.cylinders =
      leavesGroup09.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup09_shape :
    (leavesGroup09.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup09, leavesGlobal09_01, leavesGlobal09_02, leavesGlobal09_03, leavesGlobal09_04, leavesGlobal09_05, leavesGlobal09_06, List.all_append,
    leavesGlobal_shape_of leavesChunk09_01_shape.2 table09_01_shape,
    leavesGlobal_shape_of leavesChunk09_02_shape.2 table09_02_shape,
    leavesGlobal_shape_of leavesChunk09_03_shape.2 table09_03_shape,
    leavesGlobal_shape_of leavesChunk09_04_shape.2 table09_04_shape,
    leavesGlobal_shape_of leavesChunk09_05_shape.2 table09_05_shape,
    leavesGlobal_shape_of leavesChunk09_06_shape.2 table09_06_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global09 :
    (leavesGroup09.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup09, List.all_append,
    leavesGlobal09_01_all endsAt endsAt_natAbs table09_01_endsAt,
    leavesGlobal09_02_all endsAt endsAt_natAbs table09_02_endsAt,
    leavesGlobal09_03_all endsAt endsAt_natAbs table09_03_endsAt,
    leavesGlobal09_04_all endsAt endsAt_natAbs table09_04_endsAt,
    leavesGlobal09_05_all endsAt endsAt_natAbs table09_05_endsAt,
    leavesGlobal09_06_all endsAt endsAt_natAbs table09_06_endsAt, Bool.and_self]

theorem path_all_group09 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 9) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie09) (r := 9)
      (d := 5) (z := z) trie_check09 hz
  rw [coverTrie09_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup09_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global09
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

#print axioms trie_check09
#print axioms coverTrie09_cylinders
#print axioms leavesGroup09_shape
#print axioms all_leaves_global09
#print axioms path_all_group09

end R329Forest
