/- R329 forest cover group 21 (z % 32 = 21):
   166 leaves in 4 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group21Part1
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup21 : List (Nat × Nat × List Int) :=
  leavesGlobal21_01 ++
  leavesGlobal21_02 ++
  leavesGlobal21_03 ++
  leavesGlobal21_04

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie21 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.leaf 21 2048) (.node (.node (.node (.node (.leaf 1045 32768) (.leaf 17429 32768)) (.leaf 9237 16384)) (.leaf 5141 8192)) (.leaf 3093 4096))) (.node (.node (.node (.leaf 533 8192) (.node (.node (.leaf 4629 32768) (.leaf 21013 32768)) (.leaf 12821 16384))) (.leaf 2581 4096)) (.node (.leaf 1557 4096) (.node (.leaf 3605 8192) (.node (.leaf 7701 16384) (.leaf 15893 16384)))))) (.node (.node (.leaf 277 2048) (.leaf 1301 2048)) (.node (.node (.leaf 789 4096) (.leaf 2837 4096)) (.node (.node (.leaf 1813 8192) (.leaf 5909 8192)) (.node (.node (.leaf 3861 16384) (.node (.leaf 12053 32768) (.leaf 28437 32768))) (.node (.leaf 7957 16384) (.leaf 16149 16384))))))) (.node (.node (.node (.node (.node (.leaf 149 8192) (.leaf 4245 8192)) (.node (.node (.leaf 2197 16384) (.leaf 10389 16384)) (.leaf 6293 8192))) (.node (.leaf 1173 4096) (.leaf 3221 4096))) (.node (.node (.node (.leaf 661 8192) (.node (.node (.leaf 4757 32768) (.leaf 21141 32768)) (.node (.leaf 12949 32768) (.node (.leaf 29333 65536) (.node (.leaf 62101 131072) (.leaf 127637 131072)))))) (.node (.node (.node (.leaf 2709 32768) (.leaf 19093 32768)) (.node (.leaf 10901 32768) (.node (.leaf 27285 65536) (.node (.leaf 60053 131072) (.leaf 125589 131072))))) (.node (.node (.leaf 6805 32768) (.leaf 23189 32768)) (.leaf 14997 16384)))) (.node (.leaf 1685 4096) (.leaf 3733 4096)))) (.node (.node (.node (.leaf 405 4096) (.leaf 2453 4096)) (.node (.leaf 1429 4096) (.node (.leaf 3477 8192) (.leaf 7573 8192)))) (.node (.leaf 917 2048) (.node (.node (.leaf 1941 8192) (.leaf 6037 8192)) (.node (.node (.leaf 3989 16384) (.leaf 12181 16384)) (.leaf 8085 8192))))))) (.node (.node (.node (.node (.node (.node (.leaf 85 8192) (.node (.leaf 4181 16384) (.node (.node (.leaf 12373 65536) (.node (.node (.leaf 45141 262144) (.leaf 176213 262144)) (.leaf 110677 131072))) (.node (.node (.node (.leaf 28757 262144) (.leaf 159829 262144)) (.leaf 94293 131072)) (.node (.node (.leaf 61525 262144) (.node (.leaf 192597 524288) (.leaf 454741 524288))) (.leaf 127061 131072)))))) (.leaf 2133 4096)) (.leaf 1109 2048)) (.node (.leaf 597 2048) (.node (.leaf 1621 4096) (.node (.node (.node (.leaf 3669 32768) (.leaf 20053 32768)) (.leaf 11861 16384)) (.leaf 7765 8192))))) (.node (.node (.leaf 341 2048) (.node (.node (.node (.leaf 1365 16384) (.leaf 9557 16384)) (.leaf 5461 8192)) (.leaf 3413 4096))) (.node (.leaf 853 2048) (.node (.leaf 1877 4096) (.node (.leaf 3925 8192) (.leaf 8021 8192)))))) (.node (.node (.node (.leaf 213 2048) (.leaf 1237 2048)) (.node (.node (.leaf 725 4096) (.leaf 2773 4096)) (.node (.node (.leaf 1749 8192) (.leaf 5845 8192)) (.node (.node (.node (.leaf 3797 32768) (.leaf 20181 32768)) (.leaf 11989 16384)) (.leaf 7893 8192))))) (.node (.node (.node (.node (.leaf 469 8192) (.node (.leaf 4565 16384) (.leaf 12757 16384))) (.leaf 2517 4096)) (.node (.leaf 1493 4096) (.node (.leaf 3541 8192) (.leaf 7637 8192)))) (.node (.node (.leaf 981 4096) (.node (.leaf 3029 8192) (.node (.leaf 7125 16384) (.leaf 15317 16384)))) (.node (.leaf 2005 4096) (.node (.node (.leaf 4053 16384) (.leaf 12245 16384)) (.leaf 8149 8192)))))))) (.node (.node (.node (.node (.leaf 53 1024) (.node (.leaf 565 2048) (.node (.node (.leaf 1589 8192) (.leaf 5685 8192)) (.leaf 3637 4096)))) (.node (.leaf 309 1024) (.node (.leaf 821 2048) (.leaf 1845 2048)))) (.node (.node (.leaf 181 1024) (.node (.node (.leaf 693 4096) (.node (.leaf 2741 8192) (.leaf 6837 8192))) (.node (.leaf 1717 4096) (.leaf 3765 4096)))) (.node (.node (.leaf 437 2048) (.node (.node (.node (.leaf 1461 16384) (.leaf 9653 16384)) (.leaf 5557 8192)) (.leaf 3509 4096))) (.node (.leaf 949 2048) (.leaf 1973 2048))))) (.node (.node (.node (.node (.node (.node (.leaf 117 8192) (.leaf 4213 8192)) (.node (.leaf 2165 8192) (.leaf 6261 8192))) (.leaf 1141 2048)) (.node (.node (.leaf 629 4096) (.leaf 2677 4096)) (.node (.node (.leaf 1653 8192) (.leaf 5749 8192)) (.leaf 3701 4096)))) (.node (.node (.leaf 373 2048) (.leaf 1397 2048)) (.leaf 885 1024))) (.node (.node (.node (.node (.node (.leaf 245 8192) (.node (.leaf 4341 16384) (.leaf 12533 16384))) (.leaf 2293 4096)) (.node (.node (.leaf 1269 8192) (.leaf 5365 8192)) (.node (.node (.leaf 3317 16384) (.leaf 11509 16384)) (.node (.leaf 7413 16384) (.leaf 15605 16384))))) (.leaf 757 1024)) (.node (.node (.leaf 501 2048) (.leaf 1525 2048)) (.node (.leaf 1013 2048) (.leaf 2037 2048)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check21 : coverTrie21.check 21 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie21_cylinders :
    coverTrie21.cylinders =
      leavesGroup21.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup21_shape :
    (leavesGroup21.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup21, leavesGlobal21_01, leavesGlobal21_02, leavesGlobal21_03, leavesGlobal21_04, List.all_append,
    leavesGlobal_shape_of leavesChunk21_01_shape.2 table21_01_shape,
    leavesGlobal_shape_of leavesChunk21_02_shape.2 table21_02_shape,
    leavesGlobal_shape_of leavesChunk21_03_shape.2 table21_03_shape,
    leavesGlobal_shape_of leavesChunk21_04_shape.2 table21_04_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global21 :
    (leavesGroup21.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup21, List.all_append,
    leavesGlobal21_01_all endsAt endsAt_natAbs table21_01_endsAt,
    leavesGlobal21_02_all endsAt endsAt_natAbs table21_02_endsAt,
    leavesGlobal21_03_all endsAt endsAt_natAbs table21_03_endsAt,
    leavesGlobal21_04_all endsAt endsAt_natAbs table21_04_endsAt, Bool.and_self]

theorem path_all_group21 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 21) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie21) (r := 21)
      (d := 5) (z := z) trie_check21 hz
  rw [coverTrie21_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup21_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global21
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

#print axioms trie_check21
#print axioms coverTrie21_cylinders
#print axioms leavesGroup21_shape
#print axioms all_leaves_global21
#print axioms path_all_group21

end R329Forest
