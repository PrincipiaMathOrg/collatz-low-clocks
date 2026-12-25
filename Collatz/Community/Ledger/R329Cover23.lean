/- R329 forest cover group 23 (z % 32 = 23):
   410 leaves in 9 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group23Part1
import Collatz.Community.Ledger.R329Group23Part2
import Collatz.Community.Ledger.R329Group23Part3
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup23 : List (Nat × Nat × List Int) :=
  leavesGlobal23_01 ++
  leavesGlobal23_02 ++
  leavesGlobal23_03 ++
  leavesGlobal23_04 ++
  leavesGlobal23_05 ++
  leavesGlobal23_06 ++
  leavesGlobal23_07 ++
  leavesGlobal23_08 ++
  leavesGlobal23_09

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie23 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 23 8192) (.node (.node (.node (.node (.leaf 4119 131072) (.node (.leaf 69655 262144) (.leaf 200727 262144))) (.leaf 36887 65536)) (.leaf 20503 32768)) (.node (.node (.node (.leaf 12311 131072) (.leaf 77847 131072)) (.node (.leaf 45079 131072) (.leaf 110615 131072))) (.leaf 28695 32768)))) (.node (.node (.leaf 2071 16384) (.leaf 10263 16384)) (.leaf 6167 8192))) (.node (.leaf 1047 4096) (.node (.node (.leaf 3095 16384) (.leaf 11287 16384)) (.node (.node (.leaf 7191 32768) (.leaf 23575 32768)) (.leaf 15383 16384))))) (.node (.node (.node (.leaf 535 8192) (.node (.node (.leaf 4631 32768) (.node (.leaf 21015 65536) (.leaf 53783 65536))) (.leaf 12823 16384))) (.node (.node (.leaf 2583 16384) (.leaf 10775 16384)) (.leaf 6679 8192))) (.node (.leaf 1559 4096) (.node (.node (.leaf 3607 16384) (.node (.leaf 11799 32768) (.leaf 28183 32768))) (.leaf 7703 8192))))) (.node (.leaf 279 1024) (.node (.node (.node (.node (.node (.leaf 791 32768) (.leaf 17175 32768)) (.leaf 8983 16384)) (.node (.node (.leaf 4887 32768) (.leaf 21271 32768)) (.leaf 13079 16384))) (.node (.leaf 2839 8192) (.leaf 6935 8192))) (.leaf 1815 2048)))) (.node (.node (.node (.leaf 151 2048) (.node (.leaf 1175 4096) (.node (.node (.node (.leaf 3223 32768) (.node (.leaf 19607 65536) (.leaf 52375 65536))) (.leaf 11415 16384)) (.node (.leaf 7319 16384) (.leaf 15511 16384))))) (.node (.node (.leaf 663 4096) (.leaf 2711 4096)) (.node (.node (.leaf 1687 8192) (.node (.leaf 5783 16384) (.leaf 13975 16384))) (.leaf 3735 4096)))) (.node (.node (.node (.node (.node (.node (.leaf 407 32768) (.leaf 16791 32768)) (.node (.node (.leaf 8599 65536) (.leaf 41367 65536)) (.leaf 24983 32768))) (.leaf 4503 8192)) (.leaf 2455 4096)) (.node (.leaf 1431 4096) (.node (.node (.node (.node (.leaf 3479 65536) (.leaf 36247 65536)) (.leaf 19863 32768)) (.leaf 11671 16384)) (.node (.leaf 7575 16384) (.leaf 15767 16384))))) (.node (.node (.leaf 919 4096) (.node (.leaf 2967 8192) (.leaf 7063 8192))) (.node (.leaf 1943 4096) (.node (.node (.leaf 3991 16384) (.leaf 12183 16384)) (.leaf 8087 8192))))))) (.node (.node (.node (.node (.node (.node (.leaf 87 8192) (.node (.leaf 4183 16384) (.leaf 12375 16384))) (.node (.leaf 2135 8192) (.leaf 6231 8192))) (.leaf 1111 2048)) (.node (.node (.leaf 599 4096) (.node (.leaf 2647 8192) (.leaf 6743 8192))) (.node (.node (.leaf 1623 8192) (.leaf 5719 8192)) (.node (.leaf 3671 8192) (.node (.leaf 7767 16384) (.leaf 15959 16384)))))) (.leaf 343 512)) (.node (.node (.node (.node (.node (.node (.node (.leaf 215 32768) (.leaf 16599 32768)) (.node (.node (.node (.leaf 8407 131072) (.leaf 73943 131072)) (.leaf 41175 65536)) (.leaf 24791 32768))) (.node (.node (.leaf 4311 32768) (.node (.node (.leaf 20695 131072) (.leaf 86231 131072)) (.leaf 53463 65536))) (.node (.leaf 12503 32768) (.leaf 28887 32768)))) (.node (.node (.leaf 2263 16384) (.node (.node (.leaf 10455 65536) (.leaf 43223 65536)) (.leaf 26839 32768))) (.node (.leaf 6359 16384) (.node (.leaf 14551 32768) (.leaf 30935 32768))))) (.node (.node (.node (.node (.leaf 1239 32768) (.leaf 17623 32768)) (.leaf 9431 16384)) (.leaf 5335 8192)) (.leaf 3287 4096))) (.node (.node (.node (.node (.node (.leaf 727 32768) (.leaf 17111 32768)) (.leaf 8919 16384)) (.node (.leaf 4823 16384) (.node (.leaf 13015 32768) (.leaf 29399 32768)))) (.leaf 2775 4096)) (.node (.node (.leaf 1751 8192) (.node (.leaf 5847 16384) (.leaf 14039 16384))) (.node (.leaf 3799 8192) (.leaf 7895 8192))))) (.node (.node (.node (.node (.node (.leaf 471 16384) (.leaf 8663 16384)) (.node (.node (.leaf 4567 32768) (.leaf 20951 32768)) (.node (.leaf 12759 32768) (.leaf 29143 32768)))) (.node (.leaf 2519 8192) (.node (.node (.node (.leaf 6615 65536) (.leaf 39383 65536)) (.node (.node (.leaf 22999 131072) (.leaf 88535 131072)) (.node (.leaf 55767 131072) (.node (.leaf 121303 262144) (.leaf 252375 262144))))) (.leaf 14807 16384)))) (.node (.node (.leaf 1495 8192) (.leaf 5591 8192)) (.node (.node (.node (.leaf 3543 32768) (.leaf 19927 32768)) (.node (.node (.leaf 11735 65536) (.leaf 44503 65536)) (.node (.leaf 28119 65536) (.leaf 60887 65536)))) (.node (.leaf 7639 16384) (.node (.node (.leaf 15831 65536) (.leaf 48599 65536)) (.leaf 32215 32768)))))) (.node (.node (.node (.leaf 983 8192) (.node (.leaf 5079 16384) (.leaf 13271 16384))) (.node (.leaf 3031 8192) (.leaf 7127 8192))) (.node (.node (.leaf 2007 8192) (.leaf 6103 8192)) (.node (.node (.node (.leaf 4055 32768) (.leaf 20439 32768)) (.leaf 12247 16384)) (.node (.node (.node (.leaf 8151 65536) (.leaf 40919 65536)) (.leaf 24535 32768)) (.leaf 16343 16384))))))))) (.node (.node (.node (.node (.node (.leaf 55 2048) (.node (.node (.leaf 1079 8192) (.node (.leaf 5175 16384) (.leaf 13367 16384))) (.node (.leaf 3127 8192) (.leaf 7223 8192)))) (.node (.node (.node (.node (.leaf 567 16384) (.node (.leaf 8759 32768) (.leaf 25143 32768))) (.leaf 4663 8192)) (.node (.leaf 2615 8192) (.node (.leaf 6711 16384) (.leaf 14903 16384)))) (.node (.node (.leaf 1591 8192) (.leaf 5687 8192)) (.leaf 3639 4096)))) (.node (.node (.node (.node (.leaf 311 8192) (.node (.node (.leaf 4407 32768) (.leaf 20791 32768)) (.node (.leaf 12599 32768) (.node (.leaf 28983 65536) (.leaf 61751 65536))))) (.node (.leaf 2359 8192) (.node (.leaf 6455 16384) (.leaf 14647 16384)))) (.node (.leaf 1335 4096) (.node (.node (.node (.node (.leaf 3383 65536) (.leaf 36151 65536)) (.leaf 19767 32768)) (.leaf 11575 16384)) (.node (.leaf 7479 16384) (.leaf 15671 16384))))) (.node (.node (.node (.node (.leaf 823 16384) (.leaf 9015 16384)) (.leaf 4919 8192)) (.node (.node (.leaf 2871 16384) (.leaf 11063 16384)) (.leaf 6967 8192))) (.node (.node (.node (.leaf 1847 16384) (.leaf 10039 16384)) (.node (.node (.leaf 5943 32768) (.leaf 22327 32768)) (.leaf 14135 16384))) (.node (.node (.leaf 3895 16384) (.node (.leaf 12087 32768) (.node (.leaf 28471 65536) (.leaf 61239 65536)))) (.node (.leaf 7991 16384) (.node (.leaf 16183 32768) (.leaf 32567 32768)))))))) (.node (.node (.node (.node (.node (.node (.leaf 183 16384) (.node (.node (.leaf 8375 65536) (.node (.node (.leaf 41143 262144) (.leaf 172215 262144)) (.leaf 106679 131072))) (.leaf 24759 32768))) (.leaf 4279 8192)) (.node (.node (.leaf 2231 16384) (.leaf 10423 16384)) (.node (.leaf 6327 16384) (.leaf 14519 16384)))) (.node (.leaf 1207 4096) (.leaf 3255 4096))) (.leaf 695 1024)) (.node (.node (.node (.node (.leaf 439 8192) (.node (.leaf 4535 16384) (.leaf 12727 16384))) (.node (.node (.leaf 2487 16384) (.node (.node (.leaf 10679 65536) (.leaf 43447 65536)) (.node (.leaf 27063 65536) (.node (.leaf 59831 131072) (.leaf 125367 131072))))) (.node (.node (.node (.leaf 6583 65536) (.leaf 39351 65536)) (.leaf 22967 32768)) (.leaf 14775 16384)))) (.node (.node (.node (.leaf 1463 16384) (.node (.node (.node (.node (.leaf 9655 262144) (.leaf 140727 262144)) (.leaf 75191 131072)) (.leaf 42423 65536)) (.leaf 26039 32768))) (.leaf 5559 8192)) (.node (.node (.node (.leaf 3511 32768) (.leaf 19895 32768)) (.leaf 11703 16384)) (.node (.node (.node (.node (.leaf 7607 131072) (.leaf 73143 131072)) (.leaf 40375 65536)) (.leaf 23991 32768)) (.leaf 15799 16384))))) (.node (.node (.leaf 951 4096) (.node (.leaf 2999 8192) (.node (.leaf 7095 16384) (.leaf 15287 16384)))) (.node (.leaf 1975 4096) (.node (.leaf 4023 8192) (.node (.leaf 8119 16384) (.leaf 16311 16384)))))))) (.node (.node (.node (.node (.node (.node (.leaf 119 8192) (.leaf 4215 8192)) (.node (.node (.leaf 2167 16384) (.leaf 10359 16384)) (.leaf 6263 8192))) (.node (.node (.node (.node (.leaf 1143 32768) (.leaf 17527 32768)) (.node (.leaf 9335 32768) (.leaf 25719 32768))) (.leaf 5239 8192)) (.node (.leaf 3191 8192) (.node (.leaf 7287 16384) (.leaf 15479 16384))))) (.node (.node (.leaf 631 4096) (.node (.node (.leaf 2679 16384) (.leaf 10871 16384)) (.leaf 6775 8192))) (.leaf 1655 2048))) (.node (.node (.node (.node (.leaf 375 8192) (.leaf 4471 8192)) (.node (.leaf 2423 8192) (.leaf 6519 8192))) (.node (.node (.leaf 1399 8192) (.leaf 5495 8192)) (.leaf 3447 4096))) (.node (.leaf 887 2048) (.node (.leaf 1911 4096) (.node (.leaf 3959 8192) (.node (.leaf 8055 16384) (.leaf 16247 16384))))))) (.node (.node (.node (.node (.node (.leaf 247 8192) (.node (.leaf 4343 16384) (.leaf 12535 16384))) (.leaf 2295 4096)) (.node (.leaf 1271 4096) (.node (.leaf 3319 8192) (.leaf 7415 8192)))) (.node (.node (.node (.node (.leaf 759 16384) (.leaf 8951 16384)) (.node (.node (.leaf 4855 32768) (.node (.leaf 21239 65536) (.leaf 54007 65536))) (.node (.node (.leaf 13047 65536) (.node (.leaf 45815 131072) (.leaf 111351 131072))) (.node (.leaf 29431 65536) (.node (.leaf 62199 131072) (.leaf 127735 131072)))))) (.node (.node (.leaf 2807 16384) (.node (.leaf 10999 32768) (.leaf 27383 32768))) (.node (.node (.node (.leaf 6903 65536) (.leaf 39671 65536)) (.node (.leaf 23287 65536) (.node (.leaf 56055 131072) (.node (.leaf 121591 262144) (.leaf 252663 262144))))) (.leaf 15095 16384)))) (.node (.leaf 1783 4096) (.node (.node (.leaf 3831 16384) (.node (.leaf 12023 32768) (.leaf 28407 32768))) (.node (.leaf 7927 16384) (.leaf 16119 16384)))))) (.node (.node (.node (.leaf 503 4096) (.node (.leaf 2551 8192) (.leaf 6647 8192))) (.node (.leaf 1527 4096) (.node (.node (.leaf 3575 16384) (.leaf 11767 16384)) (.leaf 7671 8192)))) (.node (.node (.node (.node (.leaf 1015 16384) (.leaf 9207 16384)) (.node (.node (.node (.node (.node (.leaf 5111 262144) (.node (.leaf 136183 524288) (.leaf 398327 524288))) (.leaf 70647 131072)) (.node (.node (.leaf 37879 262144) (.leaf 168951 262144)) (.leaf 103415 131072))) (.leaf 21495 32768)) (.node (.leaf 13303 32768) (.leaf 29687 32768)))) (.node (.node (.leaf 3063 16384) (.node (.leaf 11255 32768) (.node (.leaf 27639 65536) (.leaf 60407 65536)))) (.node (.node (.node (.leaf 7159 65536) (.node (.leaf 39927 131072) (.node (.node (.leaf 105463 524288) (.node (.leaf 367607 1048576) (.leaf 891895 1048576))) (.leaf 236535 262144)))) (.leaf 23543 32768)) (.leaf 15351 16384)))) (.node (.node (.node (.leaf 2039 16384) (.node (.leaf 10231 32768) (.leaf 26615 32768))) (.node (.node (.node (.node (.leaf 6135 131072) (.node (.node (.node (.leaf 71671 1048576) (.leaf 595959 1048576)) (.leaf 333815 524288)) (.leaf 202743 262144))) (.leaf 38903 65536)) (.node (.node (.leaf 22519 131072) (.node (.leaf 88055 262144) (.leaf 219127 262144))) (.leaf 55287 65536))) (.node (.node (.node (.node (.leaf 14327 262144) (.leaf 145399 262144)) (.leaf 79863 131072)) (.leaf 47095 65536)) (.leaf 30711 32768)))) (.node (.node (.node (.leaf 4087 32768) (.node (.leaf 20471 65536) (.node (.node (.leaf 53239 262144) (.leaf 184311 262144)) (.node (.leaf 118775 262144) (.leaf 249847 262144))))) (.node (.node (.node (.leaf 12279 131072) (.node (.node (.node (.leaf 77815 1048576) (.node (.leaf 602103 2097152) (.node (.node (.leaf 1650679 8388608) (.node (.leaf 5844983 16777216) (.leaf 14233591 16777216))) (.node (.leaf 3747831 8388608) (.node (.leaf 7942135 16777216) (.leaf 16330743 16777216)))))) (.leaf 339959 524288)) (.node (.leaf 208887 524288) (.leaf 471031 524288)))) (.node (.leaf 45047 131072) (.leaf 110583 131072))) (.leaf 28663 32768))) (.node (.node (.node (.leaf 8183 65536) (.node (.node (.leaf 40951 262144) (.leaf 172023 262144)) (.leaf 106487 131072))) (.leaf 24567 32768)) (.leaf 16375 16384))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check23 : coverTrie23.check 23 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie23_cylinders :
    coverTrie23.cylinders =
      leavesGroup23.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup23_shape :
    (leavesGroup23.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup23, leavesGlobal23_01, leavesGlobal23_02, leavesGlobal23_03, leavesGlobal23_04, leavesGlobal23_05, leavesGlobal23_06, leavesGlobal23_07, leavesGlobal23_08, leavesGlobal23_09, List.all_append,
    leavesGlobal_shape_of leavesChunk23_01_shape.2 table23_01_shape,
    leavesGlobal_shape_of leavesChunk23_02_shape.2 table23_02_shape,
    leavesGlobal_shape_of leavesChunk23_03_shape.2 table23_03_shape,
    leavesGlobal_shape_of leavesChunk23_04_shape.2 table23_04_shape,
    leavesGlobal_shape_of leavesChunk23_05_shape.2 table23_05_shape,
    leavesGlobal_shape_of leavesChunk23_06_shape.2 table23_06_shape,
    leavesGlobal_shape_of leavesChunk23_07_shape.2 table23_07_shape,
    leavesGlobal_shape_of leavesChunk23_08_shape.2 table23_08_shape,
    leavesGlobal_shape_of leavesChunk23_09_shape.2 table23_09_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global23 :
    (leavesGroup23.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup23, List.all_append,
    leavesGlobal23_01_all endsAt endsAt_natAbs table23_01_endsAt,
    leavesGlobal23_02_all endsAt endsAt_natAbs table23_02_endsAt,
    leavesGlobal23_03_all endsAt endsAt_natAbs table23_03_endsAt,
    leavesGlobal23_04_all endsAt endsAt_natAbs table23_04_endsAt,
    leavesGlobal23_05_all endsAt endsAt_natAbs table23_05_endsAt,
    leavesGlobal23_06_all endsAt endsAt_natAbs table23_06_endsAt,
    leavesGlobal23_07_all endsAt endsAt_natAbs table23_07_endsAt,
    leavesGlobal23_08_all endsAt endsAt_natAbs table23_08_endsAt,
    leavesGlobal23_09_all endsAt endsAt_natAbs table23_09_endsAt, Bool.and_self]

theorem path_all_group23 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 23) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie23) (r := 23)
      (d := 5) (z := z) trie_check23 hz
  rw [coverTrie23_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup23_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global23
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

#print axioms trie_check23
#print axioms coverTrie23_cylinders
#print axioms leavesGroup23_shape
#print axioms all_leaves_global23
#print axioms path_all_group23

end R329Forest
