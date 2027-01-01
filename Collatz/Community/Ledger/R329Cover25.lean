/- R329 forest cover group 25 (z % 32 = 25):
   265 leaves in 6 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group25Part1
import Collatz.Community.Ledger.R329Group25Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup25 : List (Nat × Nat × List Int) :=
  leavesGlobal25_01 ++
  leavesGlobal25_02 ++
  leavesGlobal25_03 ++
  leavesGlobal25_04 ++
  leavesGlobal25_05 ++
  leavesGlobal25_06

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie25 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.leaf 25 2048) (.leaf 1049 2048)) (.node (.node (.node (.node (.leaf 537 16384) (.leaf 8729 16384)) (.leaf 4633 8192)) (.node (.node (.node (.node (.leaf 2585 65536) (.leaf 35353 65536)) (.node (.leaf 18969 65536) (.leaf 51737 65536))) (.leaf 10777 16384)) (.node (.leaf 6681 16384) (.node (.node (.node (.leaf 14873 131072) (.leaf 80409 131072)) (.node (.leaf 47641 131072) (.leaf 113177 131072))) (.node (.leaf 31257 65536) (.node (.leaf 64025 131072) (.leaf 129561 131072))))))) (.node (.node (.node (.node (.leaf 1561 32768) (.leaf 17945 32768)) (.leaf 9753 16384)) (.node (.node (.node (.leaf 5657 65536) (.leaf 38425 65536)) (.leaf 22041 32768)) (.leaf 13849 16384))) (.node (.leaf 3609 8192) (.node (.leaf 7705 16384) (.leaf 15897 16384)))))) (.node (.node (.leaf 281 2048) (.leaf 1305 2048)) (.node (.node (.node (.node (.leaf 793 16384) (.leaf 8985 16384)) (.node (.leaf 4889 16384) (.leaf 13081 16384))) (.node (.leaf 2841 8192) (.node (.node (.node (.node (.leaf 6937 131072) (.leaf 72473 131072)) (.leaf 39705 65536)) (.leaf 23321 32768)) (.leaf 15129 16384)))) (.node (.leaf 1817 4096) (.leaf 3865 4096))))) (.node (.node (.node (.node (.node (.node (.leaf 153 16384) (.node (.leaf 8345 32768) (.leaf 24729 32768))) (.leaf 4249 8192)) (.node (.node (.node (.leaf 2201 32768) (.leaf 18585 32768)) (.node (.leaf 10393 32768) (.leaf 26777 32768))) (.node (.leaf 6297 16384) (.leaf 14489 16384)))) (.node (.node (.node (.leaf 1177 16384) (.node (.leaf 9369 32768) (.node (.leaf 25753 65536) (.node (.leaf 58521 131072) (.leaf 124057 131072))))) (.node (.node (.leaf 5273 32768) (.node (.leaf 21657 65536) (.leaf 54425 65536))) (.node (.leaf 13465 32768) (.leaf 29849 32768)))) (.node (.node (.node (.leaf 3225 32768) (.node (.leaf 19609 65536) (.leaf 52377 65536))) (.node (.leaf 11417 32768) (.leaf 27801 32768))) (.node (.node (.node (.node (.leaf 7321 131072) (.leaf 72857 131072)) (.node (.leaf 40089 131072) (.leaf 105625 131072))) (.leaf 23705 32768)) (.leaf 15513 16384))))) (.node (.node (.leaf 665 4096) (.node (.leaf 2713 8192) (.leaf 6809 8192))) (.node (.node (.leaf 1689 8192) (.node (.node (.leaf 5785 32768) (.node (.node (.node (.leaf 22169 262144) (.leaf 153241 262144)) (.leaf 87705 131072)) (.node (.leaf 54937 131072) (.leaf 120473 131072)))) (.node (.node (.leaf 13977 65536) (.leaf 46745 65536)) (.leaf 30361 32768)))) (.node (.node (.leaf 3737 16384) (.leaf 11929 16384)) (.node (.node (.node (.leaf 7833 65536) (.leaf 40601 65536)) (.leaf 24217 32768)) (.node (.node (.leaf 16025 65536) (.leaf 48793 65536)) (.leaf 32409 32768))))))) (.node (.node (.leaf 409 2048) (.node (.node (.leaf 1433 8192) (.node (.node (.leaf 5529 32768) (.leaf 21913 32768)) (.leaf 13721 16384))) (.node (.node (.node (.node (.node (.node (.leaf 3481 262144) (.leaf 134553 262144)) (.leaf 69017 131072)) (.node (.leaf 36249 131072) (.leaf 101785 131072))) (.node (.node (.leaf 19865 131072) (.leaf 85401 131072)) (.node (.node (.leaf 52633 262144) (.leaf 183705 262144)) (.leaf 118169 131072)))) (.leaf 11673 16384)) (.leaf 7577 8192)))) (.node (.node (.node (.node (.leaf 921 16384) (.leaf 9113 16384)) (.leaf 5017 8192)) (.node (.leaf 2969 8192) (.node (.node (.node (.leaf 7065 65536) (.leaf 39833 65536)) (.node (.node (.leaf 23449 131072) (.node (.leaf 88985 262144) (.leaf 220057 262144))) (.leaf 56217 65536))) (.node (.node (.leaf 15257 65536) (.node (.leaf 48025 131072) (.leaf 113561 131072))) (.leaf 31641 32768))))) (.node (.leaf 1945 4096) (.node (.leaf 3993 8192) (.leaf 8089 8192))))))) (.node (.node (.leaf 89 512) (.node (.node (.node (.node (.leaf 345 8192) (.leaf 4441 8192)) (.leaf 2393 4096)) (.node (.leaf 1369 4096) (.node (.leaf 3417 8192) (.node (.leaf 7513 16384) (.node (.leaf 15705 32768) (.leaf 32089 32768)))))) (.node (.leaf 857 2048) (.node (.leaf 1881 4096) (.node (.node (.leaf 3929 16384) (.leaf 12121 16384)) (.node (.node (.leaf 8025 32768) (.leaf 24409 32768)) (.node (.leaf 16217 32768) (.leaf 32601 32768)))))))) (.node (.node (.leaf 217 1024) (.leaf 729 1024)) (.node (.node (.node (.node (.node (.leaf 473 16384) (.leaf 8665 16384)) (.leaf 4569 8192)) (.node (.node (.node (.node (.leaf 2521 65536) (.leaf 35289 65536)) (.leaf 18905 32768)) (.leaf 10713 16384)) (.node (.node (.leaf 6617 32768) (.leaf 23001 32768)) (.leaf 14809 16384)))) (.leaf 1497 2048)) (.node (.node (.node (.leaf 985 8192) (.node (.node (.leaf 5081 32768) (.leaf 21465 32768)) (.node (.leaf 13273 32768) (.leaf 29657 32768)))) (.leaf 3033 4096)) (.node (.leaf 2009 4096) (.leaf 4057 4096))))))) (.node (.node (.node (.node (.node (.leaf 57 2048) (.node (.leaf 1081 4096) (.node (.node (.node (.node (.node (.leaf 3129 131072) (.leaf 68665 131072)) (.node (.node (.leaf 35897 262144) (.node (.leaf 166969 524288) (.leaf 429113 524288))) (.node (.leaf 101433 262144) (.leaf 232505 262144)))) (.leaf 19513 32768)) (.node (.leaf 11321 32768) (.leaf 27705 32768))) (.node (.node (.leaf 7225 32768) (.node (.leaf 23609 65536) (.leaf 56377 65536))) (.leaf 15417 16384))))) (.node (.node (.leaf 569 4096) (.node (.leaf 2617 8192) (.node (.node (.node (.leaf 6713 65536) (.leaf 39481 65536)) (.leaf 23097 32768)) (.leaf 14905 16384)))) (.leaf 1593 2048))) (.node (.node (.node (.node (.node (.node (.node (.leaf 313 65536) (.node (.leaf 33081 131072) (.leaf 98617 131072))) (.leaf 16697 32768)) (.node (.node (.node (.node (.leaf 8505 262144) (.leaf 139577 262144)) (.leaf 74041 131072)) (.node (.leaf 41273 131072) (.leaf 106809 131072))) (.leaf 24889 32768))) (.leaf 4409 8192)) (.leaf 2361 4096)) (.node (.node (.leaf 1337 8192) (.node (.leaf 5433 16384) (.leaf 13625 16384))) (.leaf 3385 4096))) (.node (.leaf 825 2048) (.node (.leaf 1849 4096) (.leaf 3897 4096))))) (.node (.leaf 185 512) (.node (.node (.leaf 441 2048) (.leaf 1465 2048)) (.leaf 953 1024)))) (.node (.node (.node (.leaf 121 1024) (.node (.leaf 633 2048) (.node (.leaf 1657 4096) (.leaf 3705 4096)))) (.node (.node (.node (.leaf 377 4096) (.leaf 2425 4096)) (.node (.node (.node (.leaf 1401 16384) (.leaf 9593 16384)) (.node (.node (.leaf 5497 32768) (.leaf 21881 32768)) (.node (.leaf 13689 32768) (.leaf 30073 32768)))) (.leaf 3449 4096))) (.node (.node (.node (.leaf 889 8192) (.node (.node (.node (.node (.leaf 4985 131072) (.leaf 70521 131072)) (.leaf 37753 65536)) (.leaf 21369 32768)) (.node (.node (.leaf 13177 65536) (.node (.leaf 45945 131072) (.leaf 111481 131072))) (.node (.leaf 29561 65536) (.node (.leaf 62329 131072) (.node (.leaf 127865 262144) (.leaf 258937 262144))))))) (.node (.leaf 2937 8192) (.node (.leaf 7033 16384) (.leaf 15225 16384)))) (.leaf 1913 2048)))) (.node (.node (.node (.node (.leaf 249 4096) (.leaf 2297 4096)) (.node (.leaf 1273 4096) (.node (.leaf 3321 8192) (.leaf 7417 8192)))) (.node (.leaf 761 2048) (.node (.node (.leaf 1785 8192) (.leaf 5881 8192)) (.leaf 3833 4096)))) (.node (.node (.leaf 505 2048) (.node (.node (.leaf 1529 8192) (.node (.leaf 5625 16384) (.node (.leaf 13817 32768) (.leaf 30201 32768)))) (.leaf 3577 4096))) (.node (.leaf 1017 2048) (.node (.node (.leaf 2041 8192) (.leaf 6137 8192)) (.node (.leaf 4089 8192) (.node (.leaf 8185 16384) (.node (.leaf 16377 32768) (.node (.node (.leaf 32761 131072) (.leaf 98297 131072)) (.leaf 65529 65536))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check25 : coverTrie25.check 25 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie25_cylinders :
    coverTrie25.cylinders =
      leavesGroup25.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup25_shape :
    (leavesGroup25.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup25, leavesGlobal25_01, leavesGlobal25_02, leavesGlobal25_03, leavesGlobal25_04, leavesGlobal25_05, leavesGlobal25_06, List.all_append,
    leavesGlobal_shape_of leavesChunk25_01_shape.2 table25_01_shape,
    leavesGlobal_shape_of leavesChunk25_02_shape.2 table25_02_shape,
    leavesGlobal_shape_of leavesChunk25_03_shape.2 table25_03_shape,
    leavesGlobal_shape_of leavesChunk25_04_shape.2 table25_04_shape,
    leavesGlobal_shape_of leavesChunk25_05_shape.2 table25_05_shape,
    leavesGlobal_shape_of leavesChunk25_06_shape.2 table25_06_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global25 :
    (leavesGroup25.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup25, List.all_append,
    leavesGlobal25_01_all endsAt endsAt_natAbs table25_01_endsAt,
    leavesGlobal25_02_all endsAt endsAt_natAbs table25_02_endsAt,
    leavesGlobal25_03_all endsAt endsAt_natAbs table25_03_endsAt,
    leavesGlobal25_04_all endsAt endsAt_natAbs table25_04_endsAt,
    leavesGlobal25_05_all endsAt endsAt_natAbs table25_05_endsAt,
    leavesGlobal25_06_all endsAt endsAt_natAbs table25_06_endsAt, Bool.and_self]

theorem path_all_group25 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 25) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie25) (r := 25)
      (d := 5) (z := z) trie_check25 hz
  rw [coverTrie25_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup25_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global25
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

#print axioms trie_check25
#print axioms coverTrie25_cylinders
#print axioms leavesGroup25_shape
#print axioms all_leaves_global25
#print axioms path_all_group25

end R329Forest
