/- R329 forest cover group 8 (z % 32 = 8):
   303 leaves in 7 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group08Part1
import Collatz.Community.Ledger.R329Group08Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup08 : List (Nat × Nat × List Int) :=
  leavesGlobal08_01 ++
  leavesGlobal08_02 ++
  leavesGlobal08_03 ++
  leavesGlobal08_04 ++
  leavesGlobal08_05 ++
  leavesGlobal08_06 ++
  leavesGlobal08_07

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie08 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 8 32768) (.node (.node (.node (.leaf 16392 262144) (.leaf 147464 262144)) (.node (.leaf 81928 262144) (.leaf 213000 262144))) (.leaf 49160 65536))) (.node (.node (.node (.leaf 8200 131072) (.leaf 73736 131072)) (.leaf 40968 65536)) (.leaf 24584 32768))) (.node (.node (.leaf 4104 32768) (.leaf 20488 32768)) (.leaf 12296 16384))) (.node (.leaf 2056 8192) (.node (.leaf 6152 16384) (.node (.node (.leaf 14344 65536) (.leaf 47112 65536)) (.leaf 30728 32768))))) (.node (.node (.node (.leaf 1032 16384) (.leaf 9224 16384)) (.node (.leaf 5128 16384) (.node (.leaf 13320 32768) (.node (.node (.leaf 29704 131072) (.leaf 95240 131072)) (.leaf 62472 65536))))) (.node (.node (.leaf 3080 16384) (.node (.leaf 11272 32768) (.leaf 27656 32768))) (.leaf 7176 8192)))) (.node (.leaf 520 2048) (.node (.node (.node (.node (.leaf 1544 32768) (.leaf 17928 32768)) (.node (.leaf 9736 32768) (.leaf 26120 32768))) (.node (.leaf 5640 16384) (.node (.leaf 13832 32768) (.leaf 30216 32768)))) (.node (.node (.node (.node (.node (.leaf 3592 131072) (.node (.leaf 69128 262144) (.leaf 200200 262144))) (.leaf 36360 65536)) (.leaf 19976 32768)) (.node (.leaf 11784 32768) (.node (.leaf 28168 65536) (.leaf 60936 65536)))) (.node (.leaf 7688 16384) (.node (.node (.node (.leaf 15880 131072) (.node (.node (.node (.leaf 81416 1048576) (.leaf 605704 1048576)) (.leaf 343560 524288)) (.leaf 212488 262144))) (.node (.leaf 48648 131072) (.node (.node (.leaf 114184 524288) (.leaf 376328 524288)) (.node (.leaf 245256 524288) (.leaf 507400 524288))))) (.node (.leaf 32264 65536) (.leaf 65032 65536)))))))) (.node (.node (.node (.leaf 264 4096) (.node (.node (.leaf 2312 16384) (.leaf 10504 16384)) (.node (.node (.leaf 6408 32768) (.leaf 22792 32768)) (.node (.leaf 14600 32768) (.leaf 30984 32768))))) (.node (.node (.leaf 1288 8192) (.node (.node (.leaf 5384 32768) (.node (.node (.leaf 21768 131072) (.leaf 87304 131072)) (.node (.leaf 54536 131072) (.leaf 120072 131072)))) (.leaf 13576 16384))) (.node (.node (.leaf 3336 16384) (.node (.leaf 11528 32768) (.leaf 27912 32768))) (.node (.leaf 7432 16384) (.leaf 15624 16384))))) (.node (.leaf 776 2048) (.node (.node (.node (.node (.leaf 1800 32768) (.node (.node (.leaf 18184 131072) (.leaf 83720 131072)) (.leaf 50952 65536))) (.leaf 9992 16384)) (.node (.node (.leaf 5896 32768) (.leaf 22280 32768)) (.node (.leaf 14088 32768) (.node (.leaf 30472 65536) (.leaf 63240 65536))))) (.node (.node (.leaf 3848 16384) (.leaf 12040 16384)) (.leaf 7944 8192)))))) (.node (.node (.node (.node (.node (.leaf 136 8192) (.leaf 4232 8192)) (.leaf 2184 4096)) (.leaf 1160 2048)) (.node (.node (.node (.leaf 648 8192) (.leaf 4744 8192)) (.leaf 2696 4096)) (.node (.leaf 1672 4096) (.leaf 3720 4096)))) (.node (.leaf 392 1024) (.leaf 904 1024)))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 72 32768) (.leaf 16456 32768)) (.node (.leaf 8264 32768) (.leaf 24648 32768))) (.leaf 4168 8192)) (.node (.node (.node (.node (.node (.leaf 2120 131072) (.leaf 67656 131072)) (.node (.leaf 34888 131072) (.leaf 100424 131072))) (.leaf 18504 32768)) (.leaf 10312 16384)) (.node (.leaf 6216 16384) (.node (.leaf 14408 32768) (.leaf 30792 32768))))) (.node (.node (.node (.node (.leaf 1096 32768) (.node (.node (.leaf 17480 131072) (.node (.leaf 83016 262144) (.leaf 214088 262144))) (.leaf 50248 65536))) (.leaf 9288 16384)) (.leaf 5192 8192)) (.leaf 3144 4096))) (.node (.node (.node (.leaf 584 8192) (.node (.leaf 4680 16384) (.leaf 12872 16384))) (.node (.node (.leaf 2632 16384) (.node (.leaf 10824 32768) (.leaf 27208 32768))) (.leaf 6728 8192))) (.node (.node (.node (.node (.leaf 1608 32768) (.leaf 17992 32768)) (.node (.node (.node (.leaf 9800 131072) (.node (.leaf 75336 262144) (.leaf 206408 262144))) (.leaf 42568 65536)) (.leaf 26184 32768))) (.leaf 5704 8192)) (.node (.node (.leaf 3656 16384) (.node (.node (.leaf 11848 65536) (.leaf 44616 65536)) (.leaf 28232 32768))) (.node (.node (.node (.node (.leaf 7752 131072) (.node (.leaf 73288 262144) (.leaf 204360 262144))) (.leaf 40520 65536)) (.leaf 24136 32768)) (.leaf 15944 16384)))))) (.node (.node (.node (.leaf 328 4096) (.leaf 2376 4096)) (.node (.node (.leaf 1352 8192) (.leaf 5448 8192)) (.leaf 3400 4096))) (.leaf 840 1024))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 200 65536) (.leaf 32968 65536)) (.node (.leaf 16584 65536) (.node (.leaf 49352 131072) (.leaf 114888 131072)))) (.node (.leaf 8392 32768) (.leaf 24776 32768))) (.node (.node (.leaf 4296 32768) (.node (.leaf 20680 65536) (.node (.leaf 53448 131072) (.leaf 118984 131072)))) (.node (.node (.node (.node (.leaf 12488 262144) (.leaf 143560 262144)) (.node (.leaf 78024 262144) (.leaf 209096 262144))) (.leaf 45256 65536)) (.node (.node (.leaf 28872 131072) (.node (.leaf 94408 262144) (.leaf 225480 262144))) (.node (.leaf 61640 131072) (.leaf 127176 131072)))))) (.node (.node (.node (.node (.node (.node (.leaf 2248 262144) (.leaf 133320 262144)) (.node (.leaf 67784 262144) (.leaf 198856 262144))) (.leaf 35016 65536)) (.node (.leaf 18632 65536) (.leaf 51400 65536))) (.node (.node (.leaf 10440 65536) (.leaf 43208 65536)) (.node (.leaf 26824 65536) (.leaf 59592 65536)))) (.node (.node (.node (.node (.leaf 6344 131072) (.leaf 71880 131072)) (.leaf 39112 65536)) (.node (.leaf 22728 65536) (.node (.leaf 55496 131072) (.node (.node (.leaf 121032 524288) (.leaf 383176 524288)) (.leaf 252104 262144))))) (.leaf 14536 16384)))) (.leaf 1224 2048)) (.node (.node (.leaf 712 4096) (.node (.leaf 2760 8192) (.node (.node (.leaf 6856 32768) (.leaf 23240 32768)) (.leaf 15048 16384)))) (.node (.leaf 1736 4096) (.node (.node (.node (.node (.node (.leaf 3784 131072) (.leaf 69320 131072)) (.leaf 36552 65536)) (.node (.leaf 20168 65536) (.leaf 52936 65536))) (.node (.leaf 11976 32768) (.leaf 28360 32768))) (.node (.node (.node (.leaf 7880 65536) (.leaf 40648 65536)) (.node (.node (.leaf 24264 131072) (.node (.leaf 89800 262144) (.leaf 220872 262144))) (.leaf 57032 65536))) (.node (.node (.leaf 16072 65536) (.node (.node (.leaf 48840 262144) (.leaf 179912 262144)) (.leaf 114376 131072))) (.node (.node (.leaf 32456 131072) (.leaf 97992 131072)) (.leaf 65224 65536)))))))) (.node (.node (.leaf 456 2048) (.node (.leaf 1480 4096) (.leaf 3528 4096))) (.node (.node (.node (.node (.node (.leaf 968 32768) (.leaf 17352 32768)) (.node (.node (.leaf 9160 65536) (.leaf 41928 65536)) (.leaf 25544 32768))) (.node (.node (.node (.leaf 5064 65536) (.leaf 37832 65536)) (.leaf 21448 32768)) (.node (.node (.leaf 13256 65536) (.leaf 46024 65536)) (.node (.leaf 29640 65536) (.node (.leaf 62408 131072) (.leaf 127944 131072)))))) (.node (.node (.leaf 3016 16384) (.leaf 11208 16384)) (.node (.node (.leaf 7112 32768) (.leaf 23496 32768)) (.leaf 15304 16384)))) (.node (.node (.node (.node (.node (.node (.leaf 1992 131072) (.leaf 67528 131072)) (.leaf 34760 65536)) (.node (.leaf 18376 65536) (.node (.leaf 51144 131072) (.node (.node (.leaf 116680 524288) (.leaf 378824 524288)) (.leaf 247752 262144))))) (.leaf 10184 16384)) (.node (.node (.leaf 6088 32768) (.node (.leaf 22472 65536) (.node (.node (.leaf 55240 262144) (.node (.leaf 186312 524288) (.leaf 448456 524288))) (.node (.leaf 120776 262144) (.leaf 251848 262144))))) (.node (.leaf 14280 32768) (.node (.node (.leaf 30664 131072) (.leaf 96200 131072)) (.leaf 63432 65536))))) (.node (.node (.node (.node (.leaf 4040 65536) (.leaf 36808 65536)) (.leaf 20424 32768)) (.node (.leaf 12232 32768) (.node (.node (.node (.node (.leaf 28616 524288) (.node (.node (.leaf 290760 2097152) (.leaf 1339336 2097152)) (.leaf 815048 1048576))) (.leaf 159688 262144)) (.leaf 94152 131072)) (.node (.leaf 61384 131072) (.node (.leaf 126920 262144) (.leaf 257992 262144)))))) (.node (.node (.node (.node (.leaf 8136 131072) (.leaf 73672 131072)) (.node (.node (.leaf 40904 262144) (.leaf 171976 262144)) (.node (.node (.leaf 106440 524288) (.leaf 368584 524288)) (.node (.node (.leaf 237512 1048576) (.leaf 761800 1048576)) (.node (.leaf 499656 1048576) (.node (.leaf 1023944 2097152) (.leaf 2072520 2097152))))))) (.leaf 24520 32768)) (.node (.node (.node (.leaf 16328 131072) (.node (.node (.node (.leaf 81864 1048576) (.leaf 606152 1048576)) (.node (.node (.leaf 344008 2097152) (.leaf 1392584 2097152)) (.node (.leaf 868296 2097152) (.leaf 1916872 2097152)))) (.leaf 212936 262144))) (.node (.node (.leaf 49096 262144) (.leaf 180168 262144)) (.leaf 114632 131072))) (.node (.leaf 32712 65536) (.leaf 65480 65536))))))))))) (.leaf 40 64))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check08 : coverTrie08.check 8 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie08_cylinders :
    coverTrie08.cylinders =
      leavesGroup08.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup08_shape :
    (leavesGroup08.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup08, leavesGlobal08_01, leavesGlobal08_02, leavesGlobal08_03, leavesGlobal08_04, leavesGlobal08_05, leavesGlobal08_06, leavesGlobal08_07, List.all_append,
    leavesGlobal_shape_of leavesChunk08_01_shape.2 table08_01_shape,
    leavesGlobal_shape_of leavesChunk08_02_shape.2 table08_02_shape,
    leavesGlobal_shape_of leavesChunk08_03_shape.2 table08_03_shape,
    leavesGlobal_shape_of leavesChunk08_04_shape.2 table08_04_shape,
    leavesGlobal_shape_of leavesChunk08_05_shape.2 table08_05_shape,
    leavesGlobal_shape_of leavesChunk08_06_shape.2 table08_06_shape,
    leavesGlobal_shape_of leavesChunk08_07_shape.2 table08_07_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global08 :
    (leavesGroup08.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup08, List.all_append,
    leavesGlobal08_01_all endsAt endsAt_natAbs table08_01_endsAt,
    leavesGlobal08_02_all endsAt endsAt_natAbs table08_02_endsAt,
    leavesGlobal08_03_all endsAt endsAt_natAbs table08_03_endsAt,
    leavesGlobal08_04_all endsAt endsAt_natAbs table08_04_endsAt,
    leavesGlobal08_05_all endsAt endsAt_natAbs table08_05_endsAt,
    leavesGlobal08_06_all endsAt endsAt_natAbs table08_06_endsAt,
    leavesGlobal08_07_all endsAt endsAt_natAbs table08_07_endsAt, Bool.and_self]

theorem path_all_group08 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 8) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie08) (r := 8)
      (d := 5) (z := z) trie_check08 hz
  rw [coverTrie08_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup08_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global08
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

#print axioms trie_check08
#print axioms coverTrie08_cylinders
#print axioms leavesGroup08_shape
#print axioms all_leaves_global08
#print axioms path_all_group08

end R329Forest
