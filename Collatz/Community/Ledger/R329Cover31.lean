/- R329 forest cover group 31 (z % 32 = 31):
   268 leaves in 6 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group31Part1
import Collatz.Community.Ledger.R329Group31Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup31 : List (Nat × Nat × List Int) :=
  leavesGlobal31_01 ++
  leavesGlobal31_02 ++
  leavesGlobal31_03 ++
  leavesGlobal31_04 ++
  leavesGlobal31_05 ++
  leavesGlobal31_06

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie31 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 31 8192) (.leaf 4127 8192)) (.node (.node (.leaf 2079 16384) (.leaf 10271 16384)) (.node (.leaf 6175 16384) (.leaf 14367 16384)))) (.node (.node (.node (.leaf 1055 16384) (.leaf 9247 16384)) (.node (.node (.leaf 5151 32768) (.node (.leaf 21535 65536) (.leaf 54303 65536))) (.node (.leaf 13343 32768) (.leaf 29727 32768)))) (.leaf 3103 4096))) (.node (.node (.leaf 543 4096) (.node (.leaf 2591 8192) (.node (.leaf 6687 16384) (.node (.leaf 14879 32768) (.node (.leaf 31263 65536) (.leaf 64031 65536)))))) (.leaf 1567 2048))) (.node (.leaf 287 1024) (.node (.node (.node (.node (.leaf 799 16384) (.leaf 8991 16384)) (.leaf 4895 8192)) (.node (.leaf 2847 8192) (.leaf 6943 8192))) (.leaf 1823 2048)))) (.node (.node (.node (.leaf 159 2048) (.leaf 1183 2048)) (.node (.node (.node (.leaf 671 8192) (.node (.leaf 4767 16384) (.leaf 12959 16384))) (.leaf 2719 4096)) (.leaf 1695 2048))) (.node (.node (.node (.node (.leaf 415 8192) (.leaf 4511 8192)) (.node (.node (.leaf 2463 16384) (.node (.node (.leaf 10655 65536) (.leaf 43423 65536)) (.leaf 27039 32768))) (.node (.node (.leaf 6559 32768) (.leaf 22943 32768)) (.node (.leaf 14751 32768) (.leaf 31135 32768))))) (.node (.leaf 1439 4096) (.node (.leaf 3487 8192) (.node (.node (.node (.leaf 7583 65536) (.leaf 40351 65536)) (.leaf 23967 32768)) (.node (.node (.leaf 15775 65536) (.leaf 48543 65536)) (.leaf 32159 32768)))))) (.leaf 927 1024)))) (.node (.node (.node (.node (.leaf 95 2048) (.node (.leaf 1119 4096) (.node (.leaf 3167 8192) (.leaf 7263 8192)))) (.node (.node (.node (.leaf 607 8192) (.leaf 4703 8192)) (.node (.node (.leaf 2655 16384) (.leaf 10847 16384)) (.node (.leaf 6751 16384) (.leaf 14943 16384)))) (.node (.node (.leaf 1631 8192) (.node (.leaf 5727 16384) (.leaf 13919 16384))) (.leaf 3679 4096)))) (.node (.node (.leaf 351 2048) (.node (.leaf 1375 4096) (.node (.leaf 3423 8192) (.leaf 7519 8192)))) (.node (.node (.node (.node (.node (.leaf 863 32768) (.leaf 17247 32768)) (.leaf 9055 16384)) (.leaf 4959 8192)) (.leaf 2911 4096)) (.node (.leaf 1887 4096) (.leaf 3935 4096))))) (.node (.node (.node (.leaf 223 2048) (.node (.leaf 1247 4096) (.leaf 3295 4096))) (.node (.leaf 735 2048) (.node (.node (.node (.node (.leaf 1759 32768) (.node (.leaf 18143 65536) (.leaf 50911 65536))) (.leaf 9951 16384)) (.node (.node (.leaf 5855 32768) (.leaf 22239 32768)) (.leaf 14047 16384))) (.leaf 3807 4096)))) (.node (.leaf 479 1024) (.node (.node (.node (.node (.leaf 991 16384) (.leaf 9183 16384)) (.node (.leaf 5087 16384) (.leaf 13279 16384))) (.leaf 3039 4096)) (.node (.node (.node (.node (.node (.leaf 2015 65536) (.leaf 34783 65536)) (.leaf 18399 32768)) (.leaf 10207 16384)) (.node (.node (.node (.node (.leaf 6111 131072) (.leaf 71647 131072)) (.node (.leaf 38879 131072) (.node (.leaf 104415 262144) (.leaf 235487 262144)))) (.node (.node (.leaf 22495 131072) (.leaf 88031 131072)) (.node (.node (.node (.leaf 55263 524288) (.leaf 317407 524288)) (.leaf 186335 262144)) (.leaf 120799 131072)))) (.leaf 14303 16384))) (.leaf 4063 4096))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 63 16384) (.node (.node (.leaf 8255 65536) (.leaf 41023 65536)) (.leaf 24639 32768))) (.leaf 4159 8192)) (.leaf 2111 4096)) (.node (.node (.leaf 1087 8192) (.leaf 5183 8192)) (.leaf 3135 4096))) (.node (.leaf 575 2048) (.leaf 1599 2048))) (.node (.node (.leaf 319 2048) (.node (.node (.node (.leaf 1343 16384) (.node (.leaf 9535 32768) (.leaf 25919 32768))) (.leaf 5439 8192)) (.node (.node (.node (.node (.leaf 3391 65536) (.leaf 36159 65536)) (.node (.node (.leaf 19775 131072) (.leaf 85311 131072)) (.leaf 52543 65536))) (.leaf 11583 16384)) (.node (.node (.leaf 7487 32768) (.leaf 23871 32768)) (.leaf 15679 16384))))) (.leaf 831 1024))) (.node (.node (.node (.node (.leaf 191 4096) (.node (.node (.node (.leaf 2239 32768) (.leaf 18623 32768)) (.node (.leaf 10431 32768) (.node (.leaf 26815 65536) (.node (.leaf 59583 131072) (.node (.leaf 125119 262144) (.leaf 256191 262144)))))) (.node (.leaf 6335 16384) (.node (.leaf 14527 32768) (.node (.leaf 30911 65536) (.node (.node (.node (.node (.leaf 63679 1048576) (.node (.leaf 587967 2097152) (.leaf 1636543 2097152))) (.leaf 325823 524288)) (.node (.leaf 194751 524288) (.leaf 456895 524288))) (.node (.node (.leaf 129215 524288) (.leaf 391359 524288)) (.leaf 260287 262144)))))))) (.leaf 1215 2048)) (.node (.node (.node (.leaf 703 8192) (.node (.leaf 4799 16384) (.node (.leaf 12991 32768) (.leaf 29375 32768)))) (.node (.leaf 2751 8192) (.leaf 6847 8192))) (.node (.leaf 1727 4096) (.node (.node (.node (.node (.leaf 3775 65536) (.leaf 36543 65536)) (.node (.leaf 20159 65536) (.leaf 52927 65536))) (.node (.leaf 11967 32768) (.leaf 28351 32768))) (.node (.node (.node (.leaf 7871 65536) (.leaf 40639 65536)) (.node (.leaf 24255 65536) (.node (.leaf 57023 131072) (.leaf 122559 131072)))) (.leaf 16063 16384)))))) (.node (.node (.node (.leaf 447 4096) (.node (.node (.leaf 2495 16384) (.node (.leaf 10687 32768) (.leaf 27071 32768))) (.leaf 6591 8192))) (.node (.node (.node (.leaf 1471 16384) (.leaf 9663 16384)) (.node (.leaf 5567 16384) (.leaf 13759 16384))) (.node (.leaf 3519 8192) (.node (.leaf 7615 16384) (.node (.leaf 15807 32768) (.node (.leaf 32191 65536) (.node (.leaf 64959 131072) (.leaf 130495 131072)))))))) (.node (.node (.node (.leaf 959 8192) (.leaf 5055 8192)) (.node (.leaf 3007 8192) (.leaf 7103 8192))) (.leaf 1983 2048))))) (.node (.node (.node (.node (.node (.leaf 127 4096) (.leaf 2175 4096)) (.node (.node (.leaf 1151 8192) (.node (.leaf 5247 16384) (.leaf 13439 16384))) (.node (.leaf 3199 8192) (.node (.leaf 7295 16384) (.leaf 15487 16384))))) (.node (.leaf 639 2048) (.leaf 1663 2048))) (.node (.node (.node (.node (.leaf 383 8192) (.leaf 4479 8192)) (.node (.leaf 2431 8192) (.node (.leaf 6527 16384) (.node (.node (.leaf 14719 65536) (.leaf 47487 65536)) (.node (.node (.leaf 31103 131072) (.node (.leaf 96639 262144) (.leaf 227711 262144))) (.leaf 63871 65536)))))) (.node (.leaf 1407 4096) (.leaf 3455 4096))) (.node (.node (.node (.node (.leaf 895 16384) (.leaf 9087 16384)) (.node (.node (.leaf 4991 32768) (.leaf 21375 32768)) (.leaf 13183 16384))) (.leaf 2943 4096)) (.node (.node (.node (.node (.leaf 1919 32768) (.leaf 18303 32768)) (.leaf 10111 16384)) (.leaf 6015 8192)) (.leaf 3967 4096))))) (.node (.node (.node (.node (.node (.leaf 255 8192) (.leaf 4351 8192)) (.leaf 2303 4096)) (.leaf 1279 2048)) (.node (.leaf 767 2048) (.node (.node (.node (.leaf 1791 16384) (.leaf 9983 16384)) (.leaf 5887 8192)) (.node (.node (.leaf 3839 16384) (.leaf 12031 16384)) (.leaf 7935 8192))))) (.node (.node (.node (.node (.node (.node (.leaf 511 32768) (.leaf 16895 32768)) (.node (.leaf 8703 32768) (.leaf 25087 32768))) (.node (.leaf 4607 16384) (.leaf 12799 16384))) (.node (.node (.node (.leaf 2559 32768) (.leaf 18943 32768)) (.leaf 10751 16384)) (.leaf 6655 8192))) (.node (.leaf 1535 4096) (.node (.node (.node (.leaf 3583 32768) (.node (.node (.leaf 19967 131072) (.leaf 85503 131072)) (.leaf 52735 65536))) (.node (.node (.leaf 11775 65536) (.leaf 44543 65536)) (.leaf 28159 32768))) (.leaf 7679 8192)))) (.node (.node (.leaf 1023 4096) (.node (.node (.leaf 3071 16384) (.leaf 11263 16384)) (.leaf 7167 8192))) (.leaf 2047 2048)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check31 : coverTrie31.check 31 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie31_cylinders :
    coverTrie31.cylinders =
      leavesGroup31.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup31_shape :
    (leavesGroup31.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup31, leavesGlobal31_01, leavesGlobal31_02, leavesGlobal31_03, leavesGlobal31_04, leavesGlobal31_05, leavesGlobal31_06, List.all_append,
    leavesGlobal_shape_of leavesChunk31_01_shape.2 table31_01_shape,
    leavesGlobal_shape_of leavesChunk31_02_shape.2 table31_02_shape,
    leavesGlobal_shape_of leavesChunk31_03_shape.2 table31_03_shape,
    leavesGlobal_shape_of leavesChunk31_04_shape.2 table31_04_shape,
    leavesGlobal_shape_of leavesChunk31_05_shape.2 table31_05_shape,
    leavesGlobal_shape_of leavesChunk31_06_shape.2 table31_06_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global31 :
    (leavesGroup31.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup31, List.all_append,
    leavesGlobal31_01_all endsAt endsAt_natAbs table31_01_endsAt,
    leavesGlobal31_02_all endsAt endsAt_natAbs table31_02_endsAt,
    leavesGlobal31_03_all endsAt endsAt_natAbs table31_03_endsAt,
    leavesGlobal31_04_all endsAt endsAt_natAbs table31_04_endsAt,
    leavesGlobal31_05_all endsAt endsAt_natAbs table31_05_endsAt,
    leavesGlobal31_06_all endsAt endsAt_natAbs table31_06_endsAt, Bool.and_self]

theorem path_all_group31 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 31) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie31) (r := 31)
      (d := 5) (z := z) trie_check31 hz
  rw [coverTrie31_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup31_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global31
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

#print axioms trie_check31
#print axioms coverTrie31_cylinders
#print axioms leavesGroup31_shape
#print axioms all_leaves_global31
#print axioms path_all_group31

end R329Forest
