/- R329 forest cover group 7 (z % 32 = 7):
   500 leaves in 10 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group07Part1
import Collatz.Community.Ledger.R329Group07Part2
import Collatz.Community.Ledger.R329Group07Part3
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup07 : List (Nat × Nat × List Int) :=
  leavesGlobal07_01 ++
  leavesGlobal07_02 ++
  leavesGlobal07_03 ++
  leavesGlobal07_04 ++
  leavesGlobal07_05 ++
  leavesGlobal07_06 ++
  leavesGlobal07_07 ++
  leavesGlobal07_08 ++
  leavesGlobal07_09 ++
  leavesGlobal07_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie07 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf 7 4096) (.leaf 2055 4096)) (.leaf 1031 2048)) (.node (.node (.node (.leaf 519 8192) (.leaf 4615 8192)) (.leaf 2567 4096)) (.node (.node (.node (.leaf 1543 16384) (.leaf 9735 16384)) (.leaf 5639 8192)) (.leaf 3591 4096)))) (.node (.node (.node (.node (.leaf 263 8192) (.leaf 4359 8192)) (.node (.node (.leaf 2311 16384) (.leaf 10503 16384)) (.leaf 6407 8192))) (.node (.node (.leaf 1287 8192) (.node (.node (.leaf 5383 32768) (.leaf 21767 32768)) (.leaf 13575 16384))) (.leaf 3335 4096))) (.node (.node (.node (.leaf 775 8192) (.leaf 4871 8192)) (.node (.leaf 2823 8192) (.node (.node (.leaf 6919 32768) (.leaf 23303 32768)) (.node (.leaf 15111 32768) (.leaf 31495 32768))))) (.node (.node (.node (.node (.leaf 1799 32768) (.leaf 18183 32768)) (.leaf 9991 16384)) (.node (.leaf 5895 16384) (.node (.leaf 14087 32768) (.node (.leaf 30471 65536) (.leaf 63239 65536))))) (.node (.node (.node (.leaf 3847 32768) (.leaf 20231 32768)) (.node (.leaf 12039 32768) (.node (.leaf 28423 65536) (.node (.leaf 61191 131072) (.node (.leaf 126727 262144) (.leaf 257799 262144)))))) (.leaf 7943 8192)))))) (.node (.node (.node (.node (.node (.node (.leaf 135 16384) (.leaf 8327 16384)) (.leaf 4231 8192)) (.node (.leaf 2183 8192) (.leaf 6279 8192))) (.node (.node (.node (.leaf 1159 16384) (.leaf 9351 16384)) (.leaf 5255 8192)) (.leaf 3207 4096))) (.node (.node (.node (.node (.node (.leaf 647 32768) (.node (.leaf 17031 65536) (.leaf 49799 65536))) (.node (.leaf 8839 32768) (.leaf 25223 32768))) (.node (.leaf 4743 16384) (.leaf 12935 16384))) (.node (.leaf 2695 8192) (.leaf 6791 8192))) (.node (.leaf 1671 4096) (.node (.node (.node (.leaf 3719 32768) (.leaf 20103 32768)) (.leaf 11911 16384)) (.node (.node (.node (.leaf 7815 65536) (.leaf 40583 65536)) (.node (.node (.leaf 24199 131072) (.leaf 89735 131072)) (.leaf 56967 65536))) (.leaf 16007 16384)))))) (.node (.node (.node (.node (.node (.node (.leaf 391 32768) (.leaf 16775 32768)) (.node (.leaf 8583 32768) (.node (.node (.leaf 24967 131072) (.leaf 90503 131072)) (.leaf 57735 65536)))) (.node (.leaf 4487 16384) (.leaf 12679 16384))) (.node (.node (.node (.node (.leaf 2439 65536) (.leaf 35207 65536)) (.leaf 18823 32768)) (.node (.leaf 10631 32768) (.leaf 27015 32768))) (.leaf 6535 8192))) (.node (.leaf 1415 4096) (.leaf 3463 4096))) (.node (.node (.node (.node (.node (.node (.leaf 903 65536) (.leaf 33671 65536)) (.node (.leaf 17287 65536) (.node (.node (.leaf 50055 262144) (.leaf 181127 262144)) (.leaf 115591 131072)))) (.node (.node (.node (.leaf 9095 131072) (.leaf 74631 131072)) (.node (.leaf 41863 131072) (.leaf 107399 131072))) (.leaf 25479 32768))) (.node (.node (.node (.leaf 4999 65536) (.leaf 37767 65536)) (.node (.node (.leaf 21383 131072) (.leaf 86919 131072)) (.node (.leaf 54151 131072) (.node (.leaf 119687 262144) (.leaf 250759 262144))))) (.node (.node (.leaf 13191 65536) (.leaf 45959 65536)) (.leaf 29575 32768)))) (.node (.node (.node (.leaf 2951 32768) (.leaf 19335 32768)) (.node (.node (.leaf 11143 65536) (.leaf 43911 65536)) (.leaf 27527 32768))) (.node (.node (.node (.leaf 7047 65536) (.leaf 39815 65536)) (.leaf 23431 32768)) (.node (.leaf 15239 32768) (.leaf 31623 32768))))) (.node (.node (.leaf 1927 8192) (.node (.node (.leaf 6023 32768) (.leaf 22407 32768)) (.leaf 14215 16384))) (.node (.leaf 3975 8192) (.node (.leaf 8071 16384) (.leaf 16263 16384)))))))) (.node (.node (.node (.leaf 71 1024) (.node (.node (.node (.node (.node (.leaf 583 32768) (.node (.leaf 16967 65536) (.leaf 49735 65536))) (.node (.leaf 8775 32768) (.leaf 25159 32768))) (.node (.leaf 4679 16384) (.leaf 12871 16384))) (.node (.leaf 2631 8192) (.node (.node (.leaf 6727 32768) (.leaf 23111 32768)) (.leaf 14919 16384)))) (.node (.leaf 1607 4096) (.node (.leaf 3655 8192) (.node (.leaf 7751 16384) (.leaf 15943 16384)))))) (.node (.node (.leaf 327 2048) (.node (.node (.leaf 1351 8192) (.leaf 5447 8192)) (.node (.node (.leaf 3399 16384) (.node (.leaf 11591 32768) (.leaf 27975 32768))) (.node (.leaf 7495 16384) (.leaf 15687 16384))))) (.node (.node (.node (.leaf 839 8192) (.node (.node (.leaf 4935 32768) (.node (.leaf 21319 65536) (.node (.leaf 54087 131072) (.node (.node (.node (.node (.node (.node (.node (.leaf 119623 16777216) (.leaf 8508231 16777216)) (.node (.leaf 4313927 16777216) (.leaf 12702535 16777216))) (.node (.node (.leaf 2216775 16777216) (.node (.node (.leaf 10605383 67108864) (.leaf 44159815 67108864)) (.leaf 27382599 33554432))) (.leaf 6411079 8388608))) (.leaf 1168199 2097152)) (.leaf 643911 1048576)) (.leaf 381767 524288)) (.leaf 250695 262144))))) (.node (.node (.node (.leaf 13127 131072) (.leaf 78663 131072)) (.leaf 45895 65536)) (.leaf 29511 32768)))) (.leaf 2887 4096)) (.node (.node (.node (.leaf 1863 16384) (.leaf 10055 16384)) (.node (.node (.leaf 5959 32768) (.node (.leaf 22343 65536) (.node (.leaf 55111 131072) (.leaf 120647 131072)))) (.node (.leaf 14151 32768) (.leaf 30535 32768)))) (.node (.leaf 3911 8192) (.leaf 8007 8192)))))) (.node (.node (.node (.node (.node (.leaf 199 8192) (.leaf 4295 8192)) (.node (.node (.leaf 2247 16384) (.node (.leaf 10439 32768) (.leaf 26823 32768))) (.leaf 6343 8192))) (.node (.node (.leaf 1223 8192) (.leaf 5319 8192)) (.node (.leaf 3271 8192) (.node (.leaf 7367 16384) (.leaf 15559 16384))))) (.node (.node (.node (.leaf 711 8192) (.node (.leaf 4807 16384) (.leaf 12999 16384))) (.node (.leaf 2759 8192) (.node (.node (.leaf 6855 32768) (.node (.leaf 23239 65536) (.leaf 56007 65536))) (.leaf 15047 16384)))) (.node (.node (.leaf 1735 8192) (.leaf 5831 8192)) (.leaf 3783 4096)))) (.node (.node (.node (.node (.node (.leaf 455 16384) (.leaf 8647 16384)) (.node (.node (.leaf 4551 32768) (.node (.leaf 20935 65536) (.leaf 53703 65536))) (.node (.leaf 12743 32768) (.node (.node (.node (.leaf 29127 262144) (.leaf 160199 262144)) (.node (.leaf 94663 262144) (.leaf 225735 262144))) (.leaf 61895 65536))))) (.leaf 2503 4096)) (.node (.node (.node (.leaf 1479 16384) (.node (.leaf 9671 32768) (.node (.leaf 26055 65536) (.node (.leaf 58823 131072) (.leaf 124359 131072))))) (.leaf 5575 8192)) (.node (.leaf 3527 8192) (.node (.leaf 7623 16384) (.leaf 15815 16384))))) (.node (.leaf 967 2048) (.node (.node (.leaf 1991 8192) (.leaf 6087 8192)) (.node (.leaf 4039 8192) (.leaf 8135 8192)))))))) (.node (.node (.node (.node (.node (.node (.leaf 39 4096) (.node (.leaf 2087 8192) (.node (.node (.node (.node (.leaf 6183 131072) (.leaf 71719 131072)) (.node (.leaf 38951 131072) (.node (.leaf 104487 262144) (.node (.leaf 235559 524288) (.leaf 497703 524288))))) (.leaf 22567 32768)) (.node (.node (.node (.leaf 14375 131072) (.leaf 79911 131072)) (.leaf 47143 65536)) (.node (.node (.leaf 30759 131072) (.node (.leaf 96295 262144) (.node (.leaf 227367 524288) (.leaf 489511 524288)))) (.leaf 63527 65536)))))) (.node (.node (.node (.node (.node (.leaf 1063 65536) (.leaf 33831 65536)) (.node (.node (.leaf 17447 131072) (.node (.leaf 82983 262144) (.leaf 214055 262144))) (.leaf 50215 65536))) (.node (.node (.node (.leaf 9255 131072) (.node (.node (.leaf 74791 524288) (.node (.node (.leaf 336935 2097152) (.leaf 1385511 2097152)) (.leaf 861223 1048576))) (.leaf 205863 262144))) (.leaf 42023 65536)) (.leaf 25639 32768))) (.node (.node (.node (.node (.leaf 5159 131072) (.leaf 70695 131072)) (.leaf 37927 65536)) (.node (.leaf 21543 65536) (.node (.leaf 54311 131072) (.leaf 119847 131072)))) (.leaf 13351 16384))) (.node (.node (.leaf 3111 16384) (.node (.leaf 11303 32768) (.leaf 27687 32768))) (.node (.node (.node (.node (.leaf 7207 131072) (.leaf 72743 131072)) (.leaf 39975 65536)) (.node (.node (.leaf 23591 131072) (.leaf 89127 131072)) (.leaf 56359 65536))) (.leaf 15399 16384))))) (.node (.node (.leaf 551 4096) (.node (.node (.leaf 2599 16384) (.leaf 10791 16384)) (.leaf 6695 8192))) (.node (.leaf 1575 4096) (.node (.leaf 3623 8192) (.node (.leaf 7719 16384) (.node (.node (.node (.leaf 15911 131072) (.node (.leaf 81447 262144) (.leaf 212519 262144))) (.node (.leaf 48679 131072) (.leaf 114215 131072))) (.leaf 32295 32768))))))) (.node (.node (.node (.leaf 295 4096) (.node (.leaf 2343 8192) (.leaf 6439 8192))) (.node (.leaf 1319 4096) (.node (.leaf 3367 8192) (.node (.leaf 7463 16384) (.leaf 15655 16384))))) (.node (.leaf 807 2048) (.leaf 1831 2048)))) (.node (.node (.node (.node (.node (.node (.leaf 167 16384) (.leaf 8359 16384)) (.leaf 4263 8192)) (.leaf 2215 4096)) (.node (.node (.leaf 1191 8192) (.node (.node (.leaf 5287 32768) (.leaf 21671 32768)) (.leaf 13479 16384))) (.leaf 3239 4096))) (.node (.node (.node (.leaf 679 8192) (.leaf 4775 8192)) (.leaf 2727 4096)) (.node (.node (.node (.leaf 1703 16384) (.leaf 9895 16384)) (.node (.leaf 5799 16384) (.leaf 13991 16384))) (.node (.leaf 3751 8192) (.node (.leaf 7847 16384) (.node (.leaf 16039 32768) (.leaf 32423 32768))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 423 131072) (.leaf 65959 131072)) (.leaf 33191 65536)) (.leaf 16807 32768)) (.node (.node (.node (.node (.node (.node (.leaf 8615 1048576) (.node (.leaf 532903 2097152) (.leaf 1581479 2097152))) (.leaf 270759 524288)) (.leaf 139687 262144)) (.leaf 74151 131072)) (.leaf 41383 65536)) (.node (.leaf 24999 65536) (.node (.node (.leaf 57767 262144) (.node (.node (.node (.leaf 188839 2097152) (.leaf 1237415 2097152)) (.leaf 713127 1048576)) (.leaf 450983 524288))) (.leaf 123303 131072))))) (.node (.node (.node (.leaf 4519 65536) (.leaf 37287 65536)) (.leaf 20903 32768)) (.node (.leaf 12711 32768) (.leaf 29095 32768)))) (.node (.leaf 2471 8192) (.node (.leaf 6567 16384) (.node (.node (.leaf 14759 65536) (.node (.leaf 47527 131072) (.leaf 113063 131072))) (.leaf 31143 32768))))) (.node (.node (.leaf 1447 8192) (.leaf 5543 8192)) (.node (.node (.leaf 3495 16384) (.leaf 11687 16384)) (.leaf 7591 8192)))) (.node (.node (.node (.node (.node (.leaf 935 32768) (.node (.leaf 17319 65536) (.node (.leaf 50087 131072) (.node (.leaf 115623 262144) (.node (.leaf 246695 524288) (.leaf 508839 524288)))))) (.node (.leaf 9127 32768) (.node (.leaf 25511 65536) (.node (.leaf 58279 131072) (.leaf 123815 131072))))) (.leaf 5031 8192)) (.node (.leaf 2983 8192) (.node (.node (.node (.leaf 7079 65536) (.node (.leaf 39847 131072) (.leaf 105383 131072))) (.node (.leaf 23463 65536) (.leaf 56231 65536))) (.leaf 15271 16384)))) (.node (.node (.node (.node (.leaf 1959 32768) (.leaf 18343 32768)) (.node (.node (.leaf 10151 65536) (.leaf 42919 65536)) (.leaf 26535 32768))) (.node (.node (.leaf 6055 32768) (.node (.leaf 22439 65536) (.leaf 55207 65536))) (.node (.node (.node (.leaf 14247 131072) (.leaf 79783 131072)) (.node (.leaf 47015 131072) (.node (.leaf 112551 262144) (.leaf 243623 262144)))) (.node (.node (.leaf 30631 131072) (.node (.leaf 96167 262144) (.leaf 227239 262144))) (.leaf 63399 65536))))) (.node (.node (.node (.node (.leaf 4007 65536) (.leaf 36775 65536)) (.leaf 20391 32768)) (.leaf 12199 16384)) (.node (.leaf 8103 16384) (.leaf 16295 16384)))))))) (.node (.node (.node (.node (.node (.leaf 103 4096) (.leaf 2151 4096)) (.node (.node (.leaf 1127 8192) (.leaf 5223 8192)) (.node (.node (.node (.node (.leaf 3175 65536) (.leaf 35943 65536)) (.leaf 19559 32768)) (.node (.leaf 11367 32768) (.leaf 27751 32768))) (.node (.leaf 7271 16384) (.leaf 15463 16384))))) (.node (.node (.node (.node (.node (.leaf 615 32768) (.leaf 16999 32768)) (.leaf 8807 16384)) (.leaf 4711 8192)) (.leaf 2663 4096)) (.leaf 1639 2048))) (.node (.node (.node (.node (.node (.leaf 359 16384) (.leaf 8551 16384)) (.leaf 4455 8192)) (.node (.leaf 2407 8192) (.node (.node (.node (.leaf 6503 65536) (.leaf 39271 65536)) (.leaf 22887 32768)) (.leaf 14695 16384)))) (.node (.node (.leaf 1383 8192) (.leaf 5479 8192)) (.leaf 3431 4096))) (.node (.node (.leaf 871 4096) (.node (.leaf 2919 8192) (.leaf 7015 8192))) (.leaf 1895 2048)))) (.node (.node (.node (.node (.node (.node (.leaf 231 16384) (.leaf 8423 16384)) (.leaf 4327 8192)) (.node (.node (.leaf 2279 16384) (.node (.node (.leaf 10471 65536) (.leaf 43239 65536)) (.leaf 26855 32768))) (.leaf 6375 8192))) (.node (.node (.node (.leaf 1255 16384) (.node (.node (.leaf 9447 65536) (.leaf 42215 65536)) (.leaf 25831 32768))) (.leaf 5351 8192)) (.node (.node (.leaf 3303 16384) (.node (.leaf 11495 32768) (.leaf 27879 32768))) (.node (.leaf 7399 16384) (.node (.node (.leaf 15591 65536) (.leaf 48359 65536)) (.leaf 31975 32768)))))) (.node (.leaf 743 2048) (.node (.leaf 1767 4096) (.leaf 3815 4096)))) (.node (.node (.node (.leaf 487 4096) (.node (.leaf 2535 8192) (.node (.leaf 6631 16384) (.leaf 14823 16384)))) (.node (.node (.node (.node (.leaf 1511 32768) (.node (.node (.leaf 17895 131072) (.leaf 83431 131072)) (.leaf 50663 65536))) (.node (.node (.leaf 9703 65536) (.node (.leaf 42471 131072) (.leaf 108007 131072))) (.node (.leaf 26087 65536) (.leaf 58855 65536)))) (.node (.node (.leaf 5607 32768) (.node (.leaf 21991 65536) (.leaf 54759 65536))) (.node (.leaf 13799 32768) (.leaf 30183 32768)))) (.node (.node (.leaf 3559 16384) (.node (.leaf 11751 32768) (.node (.leaf 28135 65536) (.node (.leaf 60903 131072) (.leaf 126439 131072))))) (.node (.node (.node (.node (.leaf 7655 131072) (.node (.leaf 73191 262144) (.node (.leaf 204263 524288) (.leaf 466407 524288)))) (.leaf 40423 65536)) (.leaf 24039 32768)) (.leaf 15847 16384))))) (.node (.node (.node (.node (.leaf 999 16384) (.leaf 9191 16384)) (.leaf 5095 8192)) (.node (.node (.leaf 3047 16384) (.node (.leaf 11239 32768) (.leaf 27623 32768))) (.node (.node (.leaf 7143 32768) (.leaf 23527 32768)) (.leaf 15335 16384)))) (.node (.node (.node (.leaf 2023 16384) (.node (.node (.leaf 10215 65536) (.leaf 42983 65536)) (.node (.node (.leaf 26599 131072) (.leaf 92135 131072)) (.node (.leaf 59367 131072) (.leaf 124903 131072))))) (.leaf 6119 8192)) (.node (.node (.leaf 4071 16384) (.leaf 12263 16384)) (.node (.node (.leaf 8167 32768) (.leaf 24551 32768)) (.leaf 16359 16384))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check07 : coverTrie07.check 7 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie07_cylinders :
    coverTrie07.cylinders =
      leavesGroup07.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup07_shape :
    (leavesGroup07.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup07, leavesGlobal07_01, leavesGlobal07_02, leavesGlobal07_03, leavesGlobal07_04, leavesGlobal07_05, leavesGlobal07_06, leavesGlobal07_07, leavesGlobal07_08, leavesGlobal07_09, leavesGlobal07_10, List.all_append,
    leavesGlobal_shape_of leavesChunk07_01_shape.2 table07_01_shape,
    leavesGlobal_shape_of leavesChunk07_02_shape.2 table07_02_shape,
    leavesGlobal_shape_of leavesChunk07_03_shape.2 table07_03_shape,
    leavesGlobal_shape_of leavesChunk07_04_shape.2 table07_04_shape,
    leavesGlobal_shape_of leavesChunk07_05_shape.2 table07_05_shape,
    leavesGlobal_shape_of leavesChunk07_06_shape.2 table07_06_shape,
    leavesGlobal_shape_of leavesChunk07_07_shape.2 table07_07_shape,
    leavesGlobal_shape_of leavesChunk07_08_shape.2 table07_08_shape,
    leavesGlobal_shape_of leavesChunk07_09_shape.2 table07_09_shape,
    leavesGlobal_shape_of leavesChunk07_10_shape.2 table07_10_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global07 :
    (leavesGroup07.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup07, List.all_append,
    leavesGlobal07_01_all endsAt endsAt_natAbs table07_01_endsAt,
    leavesGlobal07_02_all endsAt endsAt_natAbs table07_02_endsAt,
    leavesGlobal07_03_all endsAt endsAt_natAbs table07_03_endsAt,
    leavesGlobal07_04_all endsAt endsAt_natAbs table07_04_endsAt,
    leavesGlobal07_05_all endsAt endsAt_natAbs table07_05_endsAt,
    leavesGlobal07_06_all endsAt endsAt_natAbs table07_06_endsAt,
    leavesGlobal07_07_all endsAt endsAt_natAbs table07_07_endsAt,
    leavesGlobal07_08_all endsAt endsAt_natAbs table07_08_endsAt,
    leavesGlobal07_09_all endsAt endsAt_natAbs table07_09_endsAt,
    leavesGlobal07_10_all endsAt endsAt_natAbs table07_10_endsAt, Bool.and_self]

theorem path_all_group07 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 7) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie07) (r := 7)
      (d := 5) (z := z) trie_check07 hz
  rw [coverTrie07_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup07_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global07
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

#print axioms trie_check07
#print axioms coverTrie07_cylinders
#print axioms leavesGroup07_shape
#print axioms all_leaves_global07
#print axioms path_all_group07

end R329Forest
