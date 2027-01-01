/- R329 forest cover group 11 (z % 32 = 11):
   368 leaves in 8 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group11Part1
import Collatz.Community.Ledger.R329Group11Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup11 : List (Nat × Nat × List Int) :=
  leavesGlobal11_01 ++
  leavesGlobal11_02 ++
  leavesGlobal11_03 ++
  leavesGlobal11_04 ++
  leavesGlobal11_05 ++
  leavesGlobal11_06 ++
  leavesGlobal11_07 ++
  leavesGlobal11_08

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie11 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf 11 4096) (.leaf 2059 4096)) (.node (.leaf 1035 4096) (.node (.leaf 3083 8192) (.node (.node (.leaf 7179 32768) (.leaf 23563 32768)) (.node (.leaf 15371 32768) (.node (.node (.leaf 31755 131072) (.leaf 97291 131072)) (.leaf 64523 65536))))))) (.node (.leaf 523 2048) (.node (.node (.leaf 1547 8192) (.node (.leaf 5643 16384) (.node (.leaf 13835 32768) (.node (.leaf 30219 65536) (.node (.node (.leaf 62987 262144) (.node (.node (.leaf 194059 1048576) (.node (.leaf 718347 2097152) (.leaf 1766923 2097152))) (.leaf 456203 524288))) (.leaf 128523 131072)))))) (.node (.node (.node (.leaf 3595 32768) (.leaf 19979 32768)) (.node (.leaf 11787 32768) (.leaf 28171 32768))) (.leaf 7691 8192))))) (.node (.node (.leaf 267 2048) (.leaf 1291 2048)) (.leaf 779 1024))) (.node (.leaf 139 512) (.node (.node (.leaf 395 2048) (.node (.leaf 1419 4096) (.node (.leaf 3467 8192) (.leaf 7563 8192)))) (.node (.node (.leaf 907 4096) (.node (.leaf 2955 8192) (.node (.leaf 7051 16384) (.leaf 15243 16384)))) (.node (.node (.node (.node (.node (.leaf 1931 65536) (.leaf 34699 65536)) (.leaf 18315 32768)) (.leaf 10123 16384)) (.node (.node (.leaf 6027 32768) (.node (.leaf 22411 65536) (.leaf 55179 65536))) (.leaf 14219 16384))) (.node (.node (.node (.node (.leaf 3979 65536) (.node (.leaf 36747 131072) (.leaf 102283 131072))) (.node (.node (.node (.leaf 20363 262144) (.leaf 151435 262144)) (.leaf 85899 131072)) (.leaf 53131 65536))) (.leaf 12171 16384)) (.leaf 8075 8192))))))) (.node (.node (.node (.leaf 75 1024) (.node (.node (.leaf 587 4096) (.node (.leaf 2635 8192) (.leaf 6731 8192))) (.node (.node (.node (.node (.leaf 1611 32768) (.node (.node (.node (.leaf 17995 262144) (.leaf 149067 262144)) (.leaf 83531 131072)) (.leaf 50763 65536))) (.leaf 9803 16384)) (.node (.node (.leaf 5707 32768) (.node (.node (.leaf 22091 131072) (.leaf 87627 131072)) (.node (.leaf 54859 131072) (.node (.leaf 120395 262144) (.leaf 251467 262144))))) (.leaf 13899 16384))) (.node (.node (.node (.node (.node (.leaf 3659 131072) (.leaf 69195 131072)) (.node (.leaf 36427 131072) (.node (.leaf 101963 262144) (.node (.leaf 233035 524288) (.leaf 495179 524288))))) (.node (.leaf 20043 65536) (.node (.leaf 52811 131072) (.leaf 118347 131072)))) (.node (.node (.leaf 11851 65536) (.leaf 44619 65536)) (.node (.node (.leaf 28235 131072) (.node (.node (.leaf 93771 524288) (.leaf 355915 524288)) (.node (.leaf 224843 524288) (.node (.leaf 486987 1048576) (.leaf 1011275 1048576))))) (.leaf 61003 65536)))) (.node (.node (.node (.leaf 7755 65536) (.leaf 40523 65536)) (.leaf 24139 32768)) (.node (.leaf 15947 32768) (.leaf 32331 32768))))))) (.node (.leaf 331 1024) (.node (.node (.leaf 843 4096) (.node (.leaf 2891 8192) (.node (.node (.leaf 6987 32768) (.node (.leaf 23371 65536) (.node (.leaf 56139 131072) (.node (.node (.node (.leaf 121675 1048576) (.leaf 645963 1048576)) (.leaf 383819 524288)) (.leaf 252747 262144))))) (.node (.node (.node (.node (.leaf 15179 262144) (.leaf 146251 262144)) (.leaf 80715 131072)) (.leaf 47947 65536)) (.leaf 31563 32768))))) (.node (.node (.node (.node (.leaf 1867 32768) (.node (.node (.node (.leaf 18251 262144) (.leaf 149323 262144)) (.leaf 83787 131072)) (.node (.node (.leaf 51019 262144) (.leaf 182091 262144)) (.node (.leaf 116555 262144) (.leaf 247627 262144))))) (.node (.node (.leaf 10059 65536) (.node (.leaf 42827 131072) (.node (.leaf 108363 262144) (.leaf 239435 262144)))) (.node (.node (.node (.leaf 26443 262144) (.leaf 157515 262144)) (.leaf 91979 131072)) (.node (.node (.node (.leaf 59211 524288) (.node (.node (.leaf 321355 2097152) (.leaf 1369931 2097152)) (.leaf 845643 1048576))) (.leaf 190283 262144)) (.leaf 124747 131072))))) (.leaf 5963 8192)) (.node (.node (.node (.leaf 3915 32768) (.node (.node (.leaf 20299 131072) (.node (.node (.node (.leaf 85835 1048576) (.node (.leaf 610123 2097152) (.leaf 1658699 2097152))) (.node (.node (.leaf 347979 2097152) (.leaf 1396555 2097152)) (.leaf 872267 1048576))) (.node (.node (.node (.leaf 216907 2097152) (.leaf 1265483 2097152)) (.node (.leaf 741195 2097152) (.node (.leaf 1789771 4194304) (.leaf 3886923 4194304)))) (.leaf 479051 524288)))) (.node (.node (.node (.leaf 53067 524288) (.node (.node (.leaf 315211 2097152) (.leaf 1363787 2097152)) (.leaf 839499 1048576))) (.leaf 184139 262144)) (.node (.node (.leaf 118603 524288) (.node (.leaf 380747 1048576) (.node (.node (.node (.node (.leaf 905035 16777216) (.node (.leaf 9293643 33554432) (.leaf 26070859 33554432))) (.node (.leaf 5099339 16777216) (.leaf 13487947 16777216))) (.leaf 3002187 4194304)) (.node (.node (.leaf 1953611 8388608) (.node (.leaf 6147915 16777216) (.node (.node (.node (.node (.leaf 14536523 268435456) (.leaf 148754251 268435456)) (.leaf 81645387 134217728)) (.leaf 48090955 67108864)) (.leaf 31313739 33554432)))) (.node (.node (.leaf 4050763 16777216) (.node (.leaf 12439371 33554432) (.node (.leaf 29216587 67108864) (.leaf 62771019 67108864)))) (.leaf 8245067 8388608)))))) (.leaf 249675 262144))))) (.leaf 12107 16384)) (.node (.leaf 8011 16384) (.leaf 16203 16384))))))) (.leaf 203 256))) (.node (.node (.node (.node (.node (.leaf 43 2048) (.leaf 1067 2048)) (.node (.node (.leaf 555 4096) (.node (.leaf 2603 8192) (.node (.leaf 6699 16384) (.node (.leaf 14891 32768) (.leaf 31275 32768))))) (.node (.node (.leaf 1579 8192) (.node (.node (.node (.node (.leaf 5675 131072) (.leaf 71211 131072)) (.node (.node (.leaf 38443 262144) (.leaf 169515 262144)) (.leaf 103979 131072))) (.leaf 22059 32768)) (.node (.node (.leaf 13867 65536) (.leaf 46635 65536)) (.leaf 30251 32768)))) (.leaf 3627 4096)))) (.node (.node (.leaf 299 2048) (.node (.node (.node (.leaf 1323 16384) (.leaf 9515 16384)) (.leaf 5419 8192)) (.node (.leaf 3371 8192) (.leaf 7467 8192)))) (.node (.node (.node (.node (.node (.leaf 811 32768) (.leaf 17195 32768)) (.node (.node (.leaf 9003 65536) (.node (.leaf 41771 131072) (.node (.node (.node (.leaf 107307 1048576) (.leaf 631595 1048576)) (.node (.leaf 369451 1048576) (.leaf 893739 1048576))) (.leaf 238379 262144)))) (.leaf 25387 32768))) (.node (.node (.node (.leaf 4907 65536) (.leaf 37675 65536)) (.leaf 21291 32768)) (.node (.leaf 13099 32768) (.node (.node (.leaf 29483 131072) (.node (.leaf 95019 262144) (.leaf 226091 262144))) (.node (.leaf 62251 131072) (.leaf 127787 131072)))))) (.leaf 2859 4096)) (.node (.node (.leaf 1835 8192) (.leaf 5931 8192)) (.node (.leaf 3883 8192) (.node (.leaf 7979 16384) (.node (.node (.node (.leaf 16171 131072) (.leaf 81707 131072)) (.node (.node (.node (.leaf 48939 524288) (.leaf 311083 524288)) (.leaf 180011 262144)) (.node (.leaf 114475 262144) (.node (.leaf 245547 524288) (.leaf 507691 524288))))) (.leaf 32555 32768)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 171 65536) (.leaf 32939 65536)) (.node (.node (.leaf 16555 131072) (.leaf 82091 131072)) (.leaf 49323 65536))) (.node (.leaf 8363 32768) (.leaf 24747 32768))) (.node (.node (.node (.leaf 4267 65536) (.leaf 37035 65536)) (.node (.node (.leaf 20651 131072) (.leaf 86187 131072)) (.leaf 53419 65536))) (.leaf 12459 16384))) (.node (.leaf 2219 8192) (.node (.node (.leaf 6315 32768) (.leaf 22699 32768)) (.leaf 14507 16384)))) (.node (.node (.node (.node (.leaf 1195 32768) (.leaf 17579 32768)) (.leaf 9387 16384)) (.leaf 5291 8192)) (.leaf 3243 4096))) (.leaf 683 1024)) (.node (.node (.node (.node (.node (.node (.node (.leaf 427 65536) (.leaf 33195 65536)) (.node (.node (.leaf 16811 131072) (.node (.node (.leaf 82347 524288) (.leaf 344491 524288)) (.leaf 213419 262144))) (.leaf 49579 65536))) (.node (.leaf 8619 32768) (.leaf 25003 32768))) (.node (.node (.node (.node (.node (.node (.leaf 4523 524288) (.node (.leaf 266667 1048576) (.leaf 790955 1048576))) (.leaf 135595 262144)) (.leaf 70059 131072)) (.node (.leaf 37291 131072) (.node (.leaf 102827 262144) (.node (.leaf 233899 524288) (.leaf 496043 524288))))) (.node (.leaf 20907 65536) (.leaf 53675 65536))) (.leaf 12715 16384))) (.node (.leaf 2475 8192) (.leaf 6571 8192))) (.leaf 1451 2048)) (.node (.node (.node (.leaf 939 8192) (.leaf 5035 8192)) (.node (.node (.node (.leaf 2987 32768) (.node (.leaf 19371 65536) (.node (.leaf 52139 131072) (.leaf 117675 131072)))) (.node (.leaf 11179 32768) (.leaf 27563 32768))) (.node (.leaf 7083 16384) (.leaf 15275 16384)))) (.node (.node (.node (.node (.leaf 1963 32768) (.leaf 18347 32768)) (.node (.node (.leaf 10155 65536) (.node (.leaf 42923 131072) (.leaf 108459 131072))) (.node (.leaf 26539 65536) (.leaf 59307 65536)))) (.node (.node (.node (.leaf 6059 65536) (.leaf 38827 65536)) (.node (.leaf 22443 65536) (.leaf 55211 65536))) (.node (.leaf 14251 32768) (.leaf 30635 32768)))) (.leaf 4011 4096)))))) (.node (.node (.node (.leaf 107 1024) (.node (.node (.leaf 619 4096) (.node (.leaf 2667 8192) (.leaf 6763 8192))) (.leaf 1643 2048))) (.node (.node (.leaf 363 2048) (.node (.node (.node (.node (.node (.node (.leaf 1387 131072) (.node (.leaf 66923 262144) (.leaf 197995 262144))) (.leaf 34155 65536)) (.leaf 17771 32768)) (.leaf 9579 16384)) (.node (.node (.node (.leaf 5483 65536) (.leaf 38251 65536)) (.node (.node (.leaf 21867 131072) (.leaf 87403 131072)) (.leaf 54635 65536))) (.node (.leaf 13675 32768) (.leaf 30059 32768)))) (.node (.leaf 3435 8192) (.leaf 7531 8192)))) (.node (.node (.node (.leaf 875 8192) (.leaf 4971 8192)) (.node (.leaf 2923 8192) (.leaf 7019 8192))) (.leaf 1899 2048)))) (.node (.node (.node (.node (.node (.node (.leaf 235 16384) (.node (.node (.leaf 8427 65536) (.leaf 41195 65536)) (.leaf 24811 32768))) (.leaf 4331 8192)) (.node (.node (.node (.leaf 2283 32768) (.leaf 18667 32768)) (.node (.leaf 10475 32768) (.leaf 26859 32768))) (.leaf 6379 8192))) (.node (.leaf 1259 4096) (.node (.node (.leaf 3307 16384) (.node (.node (.node (.leaf 11499 131072) (.leaf 77035 131072)) (.node (.node (.leaf 44267 262144) (.leaf 175339 262144)) (.leaf 109803 131072))) (.node (.leaf 27883 65536) (.node (.node (.leaf 60651 262144) (.leaf 191723 262144)) (.leaf 126187 131072))))) (.node (.leaf 7403 16384) (.node (.node (.node (.leaf 15595 131072) (.leaf 81131 131072)) (.leaf 48363 65536)) (.leaf 31979 32768)))))) (.leaf 747 1024)) (.node (.node (.node (.leaf 491 4096) (.node (.node (.leaf 2539 16384) (.leaf 10731 16384)) (.leaf 6635 8192))) (.node (.node (.leaf 1515 8192) (.leaf 5611 8192)) (.node (.leaf 3563 8192) (.leaf 7659 8192)))) (.node (.leaf 1003 2048) (.node (.leaf 2027 4096) (.leaf 4075 4096))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check11 : coverTrie11.check 11 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie11_cylinders :
    coverTrie11.cylinders =
      leavesGroup11.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup11_shape :
    (leavesGroup11.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup11, leavesGlobal11_01, leavesGlobal11_02, leavesGlobal11_03, leavesGlobal11_04, leavesGlobal11_05, leavesGlobal11_06, leavesGlobal11_07, leavesGlobal11_08, List.all_append,
    leavesGlobal_shape_of leavesChunk11_01_shape.2 table11_01_shape,
    leavesGlobal_shape_of leavesChunk11_02_shape.2 table11_02_shape,
    leavesGlobal_shape_of leavesChunk11_03_shape.2 table11_03_shape,
    leavesGlobal_shape_of leavesChunk11_04_shape.2 table11_04_shape,
    leavesGlobal_shape_of leavesChunk11_05_shape.2 table11_05_shape,
    leavesGlobal_shape_of leavesChunk11_06_shape.2 table11_06_shape,
    leavesGlobal_shape_of leavesChunk11_07_shape.2 table11_07_shape,
    leavesGlobal_shape_of leavesChunk11_08_shape.2 table11_08_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global11 :
    (leavesGroup11.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup11, List.all_append,
    leavesGlobal11_01_all endsAt endsAt_natAbs table11_01_endsAt,
    leavesGlobal11_02_all endsAt endsAt_natAbs table11_02_endsAt,
    leavesGlobal11_03_all endsAt endsAt_natAbs table11_03_endsAt,
    leavesGlobal11_04_all endsAt endsAt_natAbs table11_04_endsAt,
    leavesGlobal11_05_all endsAt endsAt_natAbs table11_05_endsAt,
    leavesGlobal11_06_all endsAt endsAt_natAbs table11_06_endsAt,
    leavesGlobal11_07_all endsAt endsAt_natAbs table11_07_endsAt,
    leavesGlobal11_08_all endsAt endsAt_natAbs table11_08_endsAt, Bool.and_self]

theorem path_all_group11 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 11) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie11) (r := 11)
      (d := 5) (z := z) trie_check11 hz
  rw [coverTrie11_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup11_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global11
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

#print axioms trie_check11
#print axioms coverTrie11_cylinders
#print axioms leavesGroup11_shape
#print axioms all_leaves_global11
#print axioms path_all_group11

end R329Forest
