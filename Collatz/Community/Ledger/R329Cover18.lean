/- R329 forest cover group 18 (z % 32 = 18):
   266 leaves in 6 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group18Part1
import Collatz.Community.Ledger.R329Group18Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup18 : List (Nat × Nat × List Int) :=
  leavesGlobal18_01 ++
  leavesGlobal18_02 ++
  leavesGlobal18_03 ++
  leavesGlobal18_04 ++
  leavesGlobal18_05 ++
  leavesGlobal18_06

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie18 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 18 8192) (.node (.leaf 4114 16384) (.leaf 12306 16384))) (.leaf 2066 4096)) (.node (.leaf 1042 4096) (.leaf 3090 4096))) (.node (.node (.node (.leaf 530 8192) (.node (.leaf 4626 16384) (.leaf 12818 16384))) (.leaf 2578 4096)) (.leaf 1554 2048))) (.node (.node (.node (.node (.leaf 274 8192) (.leaf 4370 8192)) (.node (.leaf 2322 8192) (.node (.leaf 6418 16384) (.leaf 14610 16384)))) (.node (.node (.node (.leaf 1298 16384) (.node (.node (.leaf 9490 65536) (.leaf 42258 65536)) (.node (.leaf 25874 65536) (.leaf 58642 65536)))) (.node (.leaf 5394 16384) (.node (.node (.node (.leaf 13586 131072) (.node (.node (.leaf 79122 524288) (.node (.node (.leaf 341266 2097152) (.leaf 1389842 2097152)) (.leaf 865554 1048576))) (.leaf 210194 262144))) (.node (.leaf 46354 131072) (.leaf 111890 131072))) (.leaf 29970 32768)))) (.leaf 3346 4096))) (.node (.node (.node (.node (.leaf 786 16384) (.leaf 8978 16384)) (.node (.leaf 4882 16384) (.node (.node (.leaf 13074 65536) (.leaf 45842 65536)) (.node (.leaf 29458 65536) (.leaf 62226 65536))))) (.node (.leaf 2834 8192) (.leaf 6930 8192))) (.leaf 1810 2048)))) (.node (.node (.leaf 146 1024) (.node (.leaf 658 2048) (.node (.node (.leaf 1682 8192) (.leaf 5778 8192)) (.leaf 3730 4096)))) (.node (.node (.node (.leaf 402 4096) (.leaf 2450 4096)) (.leaf 1426 2048)) (.leaf 914 1024)))) (.node (.node (.node (.node (.leaf 82 2048) (.node (.node (.leaf 1106 8192) (.leaf 5202 8192)) (.node (.node (.leaf 3154 16384) (.leaf 11346 16384)) (.node (.leaf 7250 16384) (.leaf 15442 16384))))) (.node (.node (.leaf 594 4096) (.node (.node (.leaf 2642 16384) (.node (.leaf 10834 32768) (.leaf 27218 32768))) (.node (.node (.leaf 6738 32768) (.leaf 23122 32768)) (.node (.node (.leaf 14930 65536) (.leaf 47698 65536)) (.node (.leaf 31314 65536) (.leaf 64082 65536)))))) (.node (.node (.node (.node (.leaf 1618 32768) (.leaf 18002 32768)) (.leaf 9810 16384)) (.node (.leaf 5714 16384) (.leaf 13906 16384))) (.node (.leaf 3666 8192) (.node (.node (.leaf 7762 32768) (.node (.leaf 24146 65536) (.node (.node (.leaf 56914 262144) (.leaf 187986 262144)) (.leaf 122450 131072)))) (.node (.leaf 15954 32768) (.node (.leaf 32338 65536) (.leaf 65106 65536)))))))) (.node (.node (.node (.node (.node (.leaf 338 16384) (.leaf 8530 16384)) (.node (.leaf 4434 16384) (.node (.leaf 12626 32768) (.node (.leaf 29010 65536) (.leaf 61778 65536))))) (.node (.leaf 2386 8192) (.leaf 6482 8192))) (.leaf 1362 2048)) (.node (.node (.node (.leaf 850 8192) (.leaf 4946 8192)) (.leaf 2898 4096)) (.node (.leaf 1874 4096) (.node (.node (.node (.leaf 3922 32768) (.leaf 20306 32768)) (.node (.leaf 12114 32768) (.leaf 28498 32768))) (.leaf 8018 8192)))))) (.node (.leaf 210 512) (.node (.node (.node (.leaf 466 4096) (.node (.node (.node (.leaf 2514 32768) (.leaf 18898 32768)) (.leaf 10706 16384)) (.leaf 6610 8192))) (.node (.leaf 1490 4096) (.node (.node (.leaf 3538 16384) (.node (.node (.leaf 11730 65536) (.leaf 44498 65536)) (.node (.leaf 28114 65536) (.leaf 60882 65536)))) (.node (.leaf 7634 16384) (.leaf 15826 16384))))) (.node (.node (.node (.node (.leaf 978 16384) (.leaf 9170 16384)) (.node (.leaf 5074 16384) (.leaf 13266 16384))) (.node (.node (.node (.leaf 3026 32768) (.leaf 19410 32768)) (.leaf 11218 16384)) (.node (.leaf 7122 16384) (.leaf 15314 16384)))) (.leaf 2002 2048)))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 50 8192) (.leaf 4146 8192)) (.leaf 2098 4096)) (.node (.node (.node (.leaf 1074 16384) (.node (.leaf 9266 32768) (.leaf 25650 32768))) (.leaf 5170 8192)) (.leaf 3122 4096))) (.node (.node (.leaf 562 4096) (.node (.node (.node (.node (.leaf 2610 65536) (.node (.leaf 35378 131072) (.node (.leaf 100914 262144) (.leaf 231986 262144)))) (.node (.node (.node (.leaf 18994 262144) (.node (.leaf 150066 524288) (.leaf 412210 524288))) (.node (.leaf 84530 262144) (.node (.node (.leaf 215602 1048576) (.node (.leaf 739890 2097152) (.leaf 1788466 2097152))) (.leaf 477746 524288)))) (.leaf 51762 65536))) (.node (.leaf 10802 32768) (.leaf 27186 32768))) (.leaf 6706 8192))) (.node (.node (.node (.leaf 1586 16384) (.leaf 9778 16384)) (.node (.node (.leaf 5682 32768) (.leaf 22066 32768)) (.node (.node (.leaf 13874 65536) (.leaf 46642 65536)) (.leaf 30258 32768)))) (.leaf 3634 4096)))) (.leaf 306 512)) (.node (.node (.node (.leaf 178 2048) (.node (.leaf 1202 4096) (.node (.node (.leaf 3250 16384) (.leaf 11442 16384)) (.node (.leaf 7346 16384) (.leaf 15538 16384))))) (.leaf 690 1024)) (.node (.node (.node (.node (.node (.leaf 434 16384) (.leaf 8626 16384)) (.leaf 4530 8192)) (.leaf 2482 4096)) (.node (.node (.leaf 1458 8192) (.leaf 5554 8192)) (.leaf 3506 4096))) (.node (.leaf 946 2048) (.leaf 1970 2048))))) (.node (.node (.node (.node (.node (.node (.leaf 114 8192) (.node (.leaf 4210 16384) (.node (.leaf 12402 32768) (.leaf 28786 32768)))) (.leaf 2162 4096)) (.leaf 1138 2048)) (.node (.leaf 626 2048) (.node (.node (.leaf 1650 8192) (.leaf 5746 8192)) (.leaf 3698 4096)))) (.node (.node (.leaf 370 2048) (.node (.node (.node (.leaf 1394 16384) (.leaf 9586 16384)) (.leaf 5490 8192)) (.node (.leaf 3442 8192) (.leaf 7538 8192)))) (.node (.node (.node (.leaf 882 8192) (.node (.node (.leaf 4978 32768) (.node (.leaf 21362 65536) (.leaf 54130 65536))) (.node (.leaf 13170 32768) (.leaf 29554 32768)))) (.node (.leaf 2930 8192) (.leaf 7026 8192))) (.node (.leaf 1906 4096) (.node (.node (.node (.node (.node (.leaf 3954 131072) (.leaf 69490 131072)) (.leaf 36722 65536)) (.node (.node (.node (.node (.leaf 20338 524288) (.node (.leaf 282482 1048576) (.leaf 806770 1048576))) (.leaf 151410 262144)) (.node (.node (.leaf 85874 524288) (.leaf 348018 524288)) (.node (.leaf 216946 524288) (.leaf 479090 524288)))) (.leaf 53106 65536))) (.node (.node (.leaf 12146 65536) (.node (.leaf 44914 131072) (.leaf 110450 131072))) (.node (.node (.leaf 28530 131072) (.leaf 94066 131072)) (.leaf 61298 65536)))) (.leaf 8050 8192)))))) (.node (.node (.node (.node (.leaf 242 4096) (.node (.leaf 2290 8192) (.leaf 6386 8192))) (.leaf 1266 2048)) (.node (.node (.node (.node (.leaf 754 16384) (.node (.leaf 8946 32768) (.leaf 25330 32768))) (.node (.leaf 4850 16384) (.leaf 13042 16384))) (.leaf 2802 4096)) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1778 524288) (.node (.leaf 263922 1048576) (.leaf 788210 1048576))) (.leaf 132850 262144)) (.leaf 67314 131072)) (.leaf 34546 65536)) (.leaf 18162 32768)) (.node (.node (.node (.node (.node (.leaf 9970 524288) (.leaf 272114 524288)) (.leaf 141042 262144)) (.node (.node (.leaf 75506 524288) (.leaf 337650 524288)) (.node (.leaf 206578 524288) (.leaf 468722 524288)))) (.leaf 42738 65536)) (.node (.node (.leaf 26354 131072) (.node (.leaf 91890 262144) (.node (.leaf 222962 524288) (.leaf 485106 524288)))) (.node (.node (.node (.node (.leaf 59122 1048576) (.leaf 583410 1048576)) (.leaf 321266 524288)) (.leaf 190194 262144)) (.node (.node (.leaf 124658 524288) (.leaf 386802 524288)) (.leaf 255730 262144)))))) (.leaf 5874 8192)) (.leaf 3826 4096)))) (.node (.leaf 498 1024) (.node (.node (.leaf 1010 4096) (.node (.node (.node (.leaf 3058 32768) (.leaf 19442 32768)) (.leaf 11250 16384)) (.leaf 7154 8192))) (.node (.node (.node (.leaf 2034 16384) (.leaf 10226 16384)) (.leaf 6130 8192)) (.leaf 4082 4096))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check18 : coverTrie18.check 18 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie18_cylinders :
    coverTrie18.cylinders =
      leavesGroup18.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup18_shape :
    (leavesGroup18.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup18, leavesGlobal18_01, leavesGlobal18_02, leavesGlobal18_03, leavesGlobal18_04, leavesGlobal18_05, leavesGlobal18_06, List.all_append,
    leavesGlobal_shape_of leavesChunk18_01_shape.2 table18_01_shape,
    leavesGlobal_shape_of leavesChunk18_02_shape.2 table18_02_shape,
    leavesGlobal_shape_of leavesChunk18_03_shape.2 table18_03_shape,
    leavesGlobal_shape_of leavesChunk18_04_shape.2 table18_04_shape,
    leavesGlobal_shape_of leavesChunk18_05_shape.2 table18_05_shape,
    leavesGlobal_shape_of leavesChunk18_06_shape.2 table18_06_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global18 :
    (leavesGroup18.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup18, List.all_append,
    leavesGlobal18_01_all endsAt endsAt_natAbs table18_01_endsAt,
    leavesGlobal18_02_all endsAt endsAt_natAbs table18_02_endsAt,
    leavesGlobal18_03_all endsAt endsAt_natAbs table18_03_endsAt,
    leavesGlobal18_04_all endsAt endsAt_natAbs table18_04_endsAt,
    leavesGlobal18_05_all endsAt endsAt_natAbs table18_05_endsAt,
    leavesGlobal18_06_all endsAt endsAt_natAbs table18_06_endsAt, Bool.and_self]

theorem path_all_group18 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 18) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie18) (r := 18)
      (d := 5) (z := z) trie_check18 hz
  rw [coverTrie18_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup18_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global18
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

#print axioms trie_check18
#print axioms coverTrie18_cylinders
#print axioms leavesGroup18_shape
#print axioms all_leaves_global18
#print axioms path_all_group18

end R329Forest
