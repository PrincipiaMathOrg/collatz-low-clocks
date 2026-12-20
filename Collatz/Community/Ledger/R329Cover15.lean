/- R329 forest cover group 15 (z % 32 = 15):
   498 leaves in 10 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group15Part1
import Collatz.Community.Ledger.R329Group15Part2
import Collatz.Community.Ledger.R329Group15Part3
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup15 : List (Nat × Nat × List Int) :=
  leavesGlobal15_01 ++
  leavesGlobal15_02 ++
  leavesGlobal15_03 ++
  leavesGlobal15_04 ++
  leavesGlobal15_05 ++
  leavesGlobal15_06 ++
  leavesGlobal15_07 ++
  leavesGlobal15_08 ++
  leavesGlobal15_09 ++
  leavesGlobal15_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie15 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 15 16384) (.leaf 8207 16384)) (.leaf 4111 8192)) (.node (.node (.leaf 2063 16384) (.leaf 10255 16384)) (.node (.leaf 6159 16384) (.leaf 14351 16384)))) (.node (.node (.leaf 1039 8192) (.leaf 5135 8192)) (.node (.node (.node (.leaf 3087 32768) (.leaf 19471 32768)) (.leaf 11279 16384)) (.leaf 7183 8192)))) (.leaf 527 1024)) (.node (.node (.node (.leaf 271 4096) (.node (.node (.leaf 2319 16384) (.leaf 10511 16384)) (.leaf 6415 8192))) (.node (.node (.leaf 1295 8192) (.leaf 5391 8192)) (.leaf 3343 4096))) (.node (.leaf 783 2048) (.leaf 1807 2048)))) (.node (.node (.node (.node (.node (.node (.leaf 143 16384) (.leaf 8335 16384)) (.leaf 4239 8192)) (.node (.node (.leaf 2191 16384) (.node (.leaf 10383 32768) (.leaf 26767 32768))) (.node (.node (.leaf 6287 32768) (.leaf 22671 32768)) (.leaf 14479 16384)))) (.leaf 1167 2048)) (.node (.node (.leaf 655 4096) (.leaf 2703 4096)) (.node (.leaf 1679 4096) (.node (.leaf 3727 8192) (.node (.leaf 7823 16384) (.leaf 16015 16384)))))) (.node (.node (.leaf 399 2048) (.node (.leaf 1423 4096) (.node (.node (.node (.leaf 3471 32768) (.leaf 19855 32768)) (.leaf 11663 16384)) (.node (.leaf 7567 16384) (.node (.leaf 15759 32768) (.leaf 32143 32768)))))) (.node (.node (.node (.node (.node (.leaf 911 32768) (.node (.node (.node (.leaf 17295 262144) (.leaf 148367 262144)) (.leaf 82831 131072)) (.node (.leaf 50063 131072) (.node (.leaf 115599 262144) (.node (.leaf 246671 524288) (.leaf 508815 524288)))))) (.node (.leaf 9103 32768) (.leaf 25487 32768))) (.leaf 5007 8192)) (.node (.leaf 2959 8192) (.node (.leaf 7055 16384) (.node (.leaf 15247 32768) (.leaf 31631 32768))))) (.node (.leaf 1935 4096) (.node (.node (.leaf 3983 16384) (.leaf 12175 16384)) (.node (.node (.node (.leaf 8079 65536) (.leaf 40847 65536)) (.leaf 24463 32768)) (.leaf 16271 16384)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 79 16384) (.node (.node (.leaf 8271 65536) (.leaf 41039 65536)) (.node (.node (.leaf 24655 131072) (.node (.leaf 90191 262144) (.leaf 221263 262144))) (.leaf 57423 65536)))) (.leaf 4175 8192)) (.node (.node (.leaf 2127 16384) (.leaf 10319 16384)) (.node (.node (.node (.leaf 6223 65536) (.leaf 38991 65536)) (.leaf 22607 32768)) (.leaf 14415 16384)))) (.node (.node (.node (.node (.leaf 1103 32768) (.leaf 17487 32768)) (.leaf 9295 16384)) (.node (.node (.leaf 5199 32768) (.leaf 21583 32768)) (.node (.node (.node (.node (.leaf 13391 262144) (.leaf 144463 262144)) (.leaf 78927 131072)) (.node (.node (.leaf 46159 262144) (.node (.leaf 177231 524288) (.leaf 439375 524288))) (.leaf 111695 131072))) (.leaf 29775 32768)))) (.leaf 3151 4096))) (.node (.node (.node (.node (.leaf 591 16384) (.node (.node (.leaf 8783 65536) (.leaf 41551 65536)) (.node (.leaf 25167 65536) (.node (.leaf 57935 131072) (.node (.leaf 123471 262144) (.node (.node (.leaf 254543 1048576) (.leaf 778831 1048576)) (.leaf 516687 524288))))))) (.node (.node (.node (.leaf 4687 65536) (.leaf 37455 65536)) (.leaf 21071 32768)) (.node (.node (.leaf 12879 65536) (.node (.leaf 45647 131072) (.leaf 111183 131072))) (.leaf 29263 32768)))) (.leaf 2639 4096)) (.node (.node (.leaf 1615 8192) (.node (.leaf 5711 16384) (.node (.node (.node (.leaf 13903 131072) (.leaf 79439 131072)) (.node (.leaf 46671 131072) (.leaf 112207 131072))) (.leaf 30287 32768)))) (.node (.node (.leaf 3663 16384) (.node (.node (.leaf 11855 65536) (.node (.node (.leaf 44623 262144) (.leaf 175695 262144)) (.node (.leaf 110159 262144) (.leaf 241231 262144)))) (.leaf 28239 32768))) (.node (.node (.node (.node (.leaf 7759 131072) (.leaf 73295 131072)) (.leaf 40527 65536)) (.node (.leaf 24143 65536) (.node (.leaf 56911 131072) (.node (.leaf 122447 262144) (.leaf 253519 262144))))) (.node (.leaf 15951 32768) (.node (.leaf 32335 65536) (.leaf 65103 65536)))))))) (.node (.node (.node (.node (.node (.node (.leaf 335 32768) (.leaf 16719 32768)) (.node (.leaf 8527 32768) (.node (.node (.leaf 24911 131072) (.leaf 90447 131072)) (.leaf 57679 65536)))) (.leaf 4431 8192)) (.node (.leaf 2383 8192) (.node (.leaf 6479 16384) (.node (.leaf 14671 32768) (.leaf 31055 32768))))) (.node (.node (.leaf 1359 8192) (.leaf 5455 8192)) (.leaf 3407 4096))) (.node (.node (.leaf 847 4096) (.node (.leaf 2895 8192) (.node (.node (.leaf 6991 32768) (.node (.leaf 23375 65536) (.node (.leaf 56143 131072) (.node (.node (.node (.leaf 121679 1048576) (.leaf 645967 1048576)) (.leaf 383823 524288)) (.leaf 252751 262144))))) (.node (.leaf 15183 32768) (.node (.leaf 31567 65536) (.leaf 64335 65536)))))) (.node (.node (.leaf 1871 8192) (.leaf 5967 8192)) (.leaf 3919 4096))))) (.node (.node (.node (.node (.node (.node (.leaf 207 16384) (.node (.leaf 8399 32768) (.leaf 24783 32768))) (.node (.node (.leaf 4303 32768) (.leaf 20687 32768)) (.leaf 12495 16384))) (.node (.leaf 2255 8192) (.node (.node (.leaf 6351 32768) (.leaf 22735 32768)) (.leaf 14543 16384)))) (.node (.node (.leaf 1231 8192) (.node (.leaf 5327 16384) (.node (.node (.leaf 13519 65536) (.leaf 46287 65536)) (.node (.leaf 29903 65536) (.leaf 62671 65536))))) (.node (.node (.leaf 3279 16384) (.leaf 11471 16384)) (.node (.node (.node (.leaf 7375 65536) (.leaf 40143 65536)) (.node (.leaf 23759 65536) (.leaf 56527 65536))) (.node (.leaf 15567 32768) (.leaf 31951 32768)))))) (.node (.node (.node (.node (.node (.leaf 719 32768) (.node (.leaf 17103 65536) (.leaf 49871 65536))) (.node (.leaf 8911 32768) (.leaf 25295 32768))) (.leaf 4815 8192)) (.node (.node (.node (.node (.leaf 2767 65536) (.node (.leaf 35535 131072) (.leaf 101071 131072))) (.leaf 19151 32768)) (.node (.node (.leaf 10959 65536) (.leaf 43727 65536)) (.leaf 27343 32768))) (.leaf 6863 8192))) (.node (.leaf 1743 4096) (.node (.node (.leaf 3791 16384) (.node (.leaf 11983 32768) (.node (.leaf 28367 65536) (.leaf 61135 65536)))) (.node (.node (.node (.node (.leaf 7887 131072) (.leaf 73423 131072)) (.leaf 40655 65536)) (.node (.leaf 24271 65536) (.leaf 57039 65536))) (.node (.leaf 16079 32768) (.leaf 32463 32768))))))) (.node (.node (.node (.node (.node (.leaf 463 16384) (.leaf 8655 16384)) (.leaf 4559 8192)) (.node (.node (.leaf 2511 16384) (.leaf 10703 16384)) (.node (.node (.leaf 6607 32768) (.leaf 22991 32768)) (.node (.leaf 14799 32768) (.leaf 31183 32768))))) (.node (.leaf 1487 4096) (.node (.node (.node (.node (.leaf 3535 65536) (.leaf 36303 65536)) (.leaf 19919 32768)) (.node (.leaf 11727 32768) (.node (.leaf 28111 65536) (.leaf 60879 65536)))) (.node (.node (.node (.leaf 7631 65536) (.leaf 40399 65536)) (.leaf 24015 32768)) (.node (.leaf 15823 32768) (.leaf 32207 32768)))))) (.node (.node (.node (.leaf 975 8192) (.leaf 5071 8192)) (.leaf 3023 4096)) (.node (.node (.node (.leaf 1999 16384) (.leaf 10191 16384)) (.node (.leaf 6095 16384) (.node (.leaf 14287 32768) (.leaf 30671 32768)))) (.node (.leaf 4047 8192) (.leaf 8143 8192)))))))) (.node (.node (.node (.node (.node (.node (.leaf 47 4096) (.node (.leaf 2095 8192) (.leaf 6191 8192))) (.leaf 1071 2048)) (.node (.node (.leaf 559 4096) (.node (.node (.leaf 2607 16384) (.leaf 10799 16384)) (.leaf 6703 8192))) (.node (.node (.leaf 1583 8192) (.leaf 5679 8192)) (.leaf 3631 4096)))) (.node (.node (.node (.node (.node (.leaf 303 16384) (.node (.leaf 8495 32768) (.leaf 24879 32768))) (.leaf 4399 8192)) (.node (.node (.node (.leaf 2351 32768) (.leaf 18735 32768)) (.leaf 10543 16384)) (.node (.node (.node (.leaf 6447 65536) (.leaf 39215 65536)) (.leaf 22831 32768)) (.leaf 14639 16384)))) (.node (.leaf 1327 4096) (.node (.node (.node (.node (.leaf 3375 65536) (.node (.node (.node (.node (.node (.leaf 36143 2097152) (.leaf 1084719 2097152)) (.leaf 560431 1048576)) (.leaf 298287 524288)) (.leaf 167215 262144)) (.leaf 101679 131072))) (.leaf 19759 32768)) (.node (.node (.leaf 11567 65536) (.leaf 44335 65536)) (.node (.leaf 27951 65536) (.leaf 60719 65536)))) (.leaf 7471 8192)))) (.node (.node (.node (.node (.node (.node (.leaf 815 65536) (.node (.leaf 33583 131072) (.node (.node (.leaf 99119 524288) (.leaf 361263 524288)) (.leaf 230191 262144)))) (.node (.node (.leaf 17199 131072) (.node (.leaf 82735 262144) (.leaf 213807 262144))) (.node (.leaf 49967 131072) (.node (.node (.node (.leaf 115503 1048576) (.node (.leaf 639791 2097152) (.leaf 1688367 2097152))) (.node (.leaf 377647 1048576) (.leaf 901935 1048576))) (.node (.leaf 246575 524288) (.leaf 508719 524288)))))) (.node (.node (.leaf 9007 65536) (.leaf 41775 65536)) (.leaf 25391 32768))) (.node (.node (.node (.leaf 4911 65536) (.node (.leaf 37679 131072) (.leaf 103215 131072))) (.node (.leaf 21295 65536) (.leaf 54063 65536))) (.node (.leaf 13103 32768) (.leaf 29487 32768)))) (.node (.node (.node (.node (.node (.leaf 2863 131072) (.node (.node (.leaf 68399 524288) (.leaf 330543 524288)) (.node (.leaf 199471 524288) (.node (.leaf 461615 1048576) (.leaf 985903 1048576))))) (.node (.leaf 35631 131072) (.node (.leaf 101167 262144) (.node (.leaf 232239 524288) (.leaf 494383 524288))))) (.leaf 19247 32768)) (.node (.node (.leaf 11055 65536) (.node (.node (.node (.leaf 43823 524288) (.leaf 305967 524288)) (.leaf 174895 262144)) (.leaf 109359 131072))) (.node (.leaf 27439 65536) (.node (.leaf 60207 131072) (.node (.leaf 125743 262144) (.node (.leaf 256815 524288) (.leaf 518959 524288))))))) (.node (.node (.node (.node (.leaf 6959 131072) (.leaf 72495 131072)) (.leaf 39727 65536)) (.leaf 23343 32768)) (.node (.node (.node (.leaf 15151 131072) (.leaf 80687 131072)) (.leaf 47919 65536)) (.node (.node (.node (.node (.node (.leaf 31535 1048576) (.leaf 555823 1048576)) (.node (.node (.leaf 293679 2097152) (.node (.leaf 1342255 4194304) (.leaf 3439407 4194304))) (.leaf 817967 1048576))) (.node (.leaf 162607 524288) (.node (.node (.leaf 424751 2097152) (.leaf 1473327 2097152)) (.leaf 949039 1048576)))) (.leaf 97071 131072)) (.node (.node (.leaf 64303 262144) (.node (.node (.node (.leaf 195375 2097152) (.leaf 1243951 2097152)) (.node (.node (.node (.leaf 719663 8388608) (.node (.node (.leaf 4913967 33554432) (.leaf 21691183 33554432)) (.node (.leaf 13302575 33554432) (.node (.node (.leaf 30079791 134217728) (.node (.leaf 97188655 268435456) (.leaf 231406383 268435456))) (.leaf 63634223 67108864))))) (.node (.leaf 2816815 8388608) (.leaf 7011119 8388608))) (.node (.leaf 1768239 4194304) (.node (.leaf 3865391 8388608) (.leaf 8059695 8388608))))) (.leaf 457519 524288))) (.leaf 129839 131072))))))) (.node (.leaf 1839 4096) (.node (.node (.leaf 3887 16384) (.leaf 12079 16384)) (.node (.leaf 7983 16384) (.leaf 16175 16384))))))) (.node (.node (.node (.node (.leaf 175 4096) (.leaf 2223 4096)) (.node (.leaf 1199 4096) (.leaf 3247 4096))) (.node (.node (.leaf 687 4096) (.leaf 2735 4096)) (.leaf 1711 2048))) (.node (.node (.node (.node (.leaf 431 8192) (.leaf 4527 8192)) (.node (.leaf 2479 8192) (.leaf 6575 8192))) (.node (.leaf 1455 4096) (.leaf 3503 4096))) (.node (.node (.node (.node (.node (.node (.leaf 943 65536) (.node (.node (.node (.leaf 33711 524288) (.leaf 295855 524288)) (.leaf 164783 262144)) (.node (.leaf 99247 262144) (.node (.leaf 230319 524288) (.node (.leaf 492463 1048576) (.node (.leaf 1016751 2097152) (.leaf 2065327 2097152))))))) (.node (.leaf 17327 65536) (.node (.leaf 50095 131072) (.leaf 115631 131072)))) (.node (.leaf 9135 32768) (.node (.node (.node (.leaf 25519 262144) (.leaf 156591 262144)) (.leaf 91055 131072)) (.leaf 58287 65536)))) (.node (.node (.leaf 5039 32768) (.leaf 21423 32768)) (.node (.node (.node (.leaf 13231 131072) (.leaf 78767 131072)) (.leaf 45999 65536)) (.node (.leaf 29615 65536) (.leaf 62383 65536))))) (.node (.node (.node (.node (.leaf 2991 65536) (.node (.leaf 35759 131072) (.leaf 101295 131072))) (.leaf 19375 32768)) (.leaf 11183 16384)) (.node (.node (.leaf 7087 32768) (.leaf 23471 32768)) (.node (.leaf 15279 32768) (.node (.leaf 31663 65536) (.leaf 64431 65536)))))) (.node (.node (.node (.leaf 1967 16384) (.node (.leaf 10159 32768) (.node (.leaf 26543 65536) (.leaf 59311 65536)))) (.node (.node (.leaf 6063 32768) (.leaf 22447 32768)) (.node (.node (.node (.leaf 14255 131072) (.node (.leaf 79791 262144) (.leaf 210863 262144))) (.leaf 47023 65536)) (.leaf 30639 32768)))) (.node (.node (.node (.node (.leaf 4015 65536) (.node (.leaf 36783 131072) (.node (.leaf 102319 262144) (.leaf 233391 262144)))) (.leaf 20399 32768)) (.leaf 12207 16384)) (.node (.leaf 8111 16384) (.leaf 16303 16384)))))))) (.node (.node (.node (.node (.leaf 111 2048) (.node (.leaf 1135 4096) (.node (.leaf 3183 8192) (.leaf 7279 8192)))) (.node (.leaf 623 2048) (.node (.node (.node (.node (.leaf 1647 32768) (.leaf 18031 32768)) (.node (.node (.leaf 9839 65536) (.leaf 42607 65536)) (.leaf 26223 32768))) (.leaf 5743 8192)) (.node (.node (.leaf 3695 16384) (.leaf 11887 16384)) (.node (.node (.node (.leaf 7791 65536) (.leaf 40559 65536)) (.leaf 24175 32768)) (.leaf 15983 16384)))))) (.node (.node (.node (.leaf 367 4096) (.leaf 2415 4096)) (.node (.node (.leaf 1391 8192) (.leaf 5487 8192)) (.leaf 3439 4096))) (.node (.node (.leaf 879 4096) (.node (.node (.leaf 2927 16384) (.leaf 11119 16384)) (.leaf 7023 8192))) (.node (.leaf 1903 4096) (.leaf 3951 4096))))) (.node (.node (.node (.leaf 239 2048) (.node (.node (.node (.leaf 1263 16384) (.node (.leaf 9455 32768) (.leaf 25839 32768))) (.node (.node (.leaf 5359 32768) (.leaf 21743 32768)) (.node (.leaf 13551 32768) (.leaf 29935 32768)))) (.leaf 3311 4096))) (.node (.node (.leaf 751 4096) (.node (.leaf 2799 8192) (.leaf 6895 8192))) (.leaf 1775 2048))) (.node (.node (.node (.node (.node (.leaf 495 16384) (.node (.node (.leaf 8687 65536) (.leaf 41455 65536)) (.leaf 25071 32768))) (.leaf 4591 8192)) (.node (.leaf 2543 8192) (.node (.node (.leaf 6639 32768) (.leaf 23023 32768)) (.leaf 14831 16384)))) (.node (.node (.leaf 1519 8192) (.leaf 5615 8192)) (.node (.leaf 3567 8192) (.leaf 7663 8192)))) (.node (.node (.node (.leaf 1007 8192) (.leaf 5103 8192)) (.node (.leaf 3055 8192) (.leaf 7151 8192))) (.node (.leaf 2031 4096) (.leaf 4079 4096))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check15 : coverTrie15.check 15 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie15_cylinders :
    coverTrie15.cylinders =
      leavesGroup15.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup15_shape :
    (leavesGroup15.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup15, leavesGlobal15_01, leavesGlobal15_02, leavesGlobal15_03, leavesGlobal15_04, leavesGlobal15_05, leavesGlobal15_06, leavesGlobal15_07, leavesGlobal15_08, leavesGlobal15_09, leavesGlobal15_10, List.all_append,
    leavesGlobal_shape_of leavesChunk15_01_shape.2 table15_01_shape,
    leavesGlobal_shape_of leavesChunk15_02_shape.2 table15_02_shape,
    leavesGlobal_shape_of leavesChunk15_03_shape.2 table15_03_shape,
    leavesGlobal_shape_of leavesChunk15_04_shape.2 table15_04_shape,
    leavesGlobal_shape_of leavesChunk15_05_shape.2 table15_05_shape,
    leavesGlobal_shape_of leavesChunk15_06_shape.2 table15_06_shape,
    leavesGlobal_shape_of leavesChunk15_07_shape.2 table15_07_shape,
    leavesGlobal_shape_of leavesChunk15_08_shape.2 table15_08_shape,
    leavesGlobal_shape_of leavesChunk15_09_shape.2 table15_09_shape,
    leavesGlobal_shape_of leavesChunk15_10_shape.2 table15_10_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global15 :
    (leavesGroup15.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup15, List.all_append,
    leavesGlobal15_01_all endsAt endsAt_natAbs table15_01_endsAt,
    leavesGlobal15_02_all endsAt endsAt_natAbs table15_02_endsAt,
    leavesGlobal15_03_all endsAt endsAt_natAbs table15_03_endsAt,
    leavesGlobal15_04_all endsAt endsAt_natAbs table15_04_endsAt,
    leavesGlobal15_05_all endsAt endsAt_natAbs table15_05_endsAt,
    leavesGlobal15_06_all endsAt endsAt_natAbs table15_06_endsAt,
    leavesGlobal15_07_all endsAt endsAt_natAbs table15_07_endsAt,
    leavesGlobal15_08_all endsAt endsAt_natAbs table15_08_endsAt,
    leavesGlobal15_09_all endsAt endsAt_natAbs table15_09_endsAt,
    leavesGlobal15_10_all endsAt endsAt_natAbs table15_10_endsAt, Bool.and_self]

theorem path_all_group15 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 15) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie15) (r := 15)
      (d := 5) (z := z) trie_check15 hz
  rw [coverTrie15_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup15_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global15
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

#print axioms trie_check15
#print axioms coverTrie15_cylinders
#print axioms leavesGroup15_shape
#print axioms all_leaves_global15
#print axioms path_all_group15

end R329Forest
