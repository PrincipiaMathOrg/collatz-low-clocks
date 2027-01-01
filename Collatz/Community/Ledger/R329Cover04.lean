/- R329 forest cover group 4 (z % 32 = 4):
   173 leaves in 4 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group04Part1
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup04 : List (Nat × Nat × List Int) :=
  leavesGlobal04_01 ++
  leavesGlobal04_02 ++
  leavesGlobal04_03 ++
  leavesGlobal04_04

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie04 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.leaf 4 2048) (.node (.leaf 1028 4096) (.leaf 3076 4096))) (.node (.node (.node (.leaf 516 8192) (.leaf 4612 8192)) (.node (.node (.leaf 2564 16384) (.leaf 10756 16384)) (.leaf 6660 8192))) (.node (.leaf 1540 4096) (.node (.leaf 3588 8192) (.leaf 7684 8192))))) (.node (.leaf 260 1024) (.leaf 772 1024))) (.node (.node (.node (.node (.leaf 132 4096) (.node (.node (.leaf 2180 16384) (.leaf 10372 16384)) (.leaf 6276 8192))) (.node (.node (.leaf 1156 8192) (.leaf 5252 8192)) (.leaf 3204 4096))) (.node (.node (.node (.leaf 644 8192) (.leaf 4740 8192)) (.node (.leaf 2692 8192) (.leaf 6788 8192))) (.node (.leaf 1668 4096) (.node (.node (.leaf 3716 16384) (.node (.leaf 11908 32768) (.node (.leaf 28292 65536) (.leaf 61060 65536)))) (.node (.leaf 7812 16384) (.leaf 16004 16384)))))) (.leaf 388 512))) (.node (.node (.node (.node (.node (.node (.node (.leaf 68 16384) (.leaf 8260 16384)) (.node (.node (.node (.leaf 4164 65536) (.leaf 36932 65536)) (.leaf 20548 32768)) (.node (.leaf 12356 32768) (.leaf 28740 32768)))) (.node (.leaf 2116 8192) (.leaf 6212 8192))) (.node (.leaf 1092 4096) (.node (.leaf 3140 8192) (.node (.node (.leaf 7236 32768) (.node (.node (.leaf 23620 131072) (.leaf 89156 131072)) (.node (.leaf 56388 131072) (.leaf 121924 131072)))) (.leaf 15428 16384))))) (.node (.node (.node (.leaf 580 8192) (.leaf 4676 8192)) (.node (.node (.node (.node (.node (.leaf 2628 131072) (.node (.leaf 68164 262144) (.leaf 199236 262144))) (.leaf 35396 65536)) (.leaf 19012 32768)) (.node (.node (.leaf 10820 65536) (.leaf 43588 65536)) (.node (.node (.node (.leaf 27204 262144) (.leaf 158276 262144)) (.node (.node (.leaf 92740 524288) (.leaf 354884 524288)) (.node (.leaf 223812 524288) (.leaf 485956 524288)))) (.node (.leaf 59972 131072) (.leaf 125508 131072))))) (.node (.node (.node (.leaf 6724 65536) (.leaf 39492 65536)) (.leaf 23108 32768)) (.leaf 14916 16384)))) (.leaf 1604 2048))) (.node (.node (.node (.leaf 324 4096) (.leaf 2372 4096)) (.node (.leaf 1348 4096) (.node (.leaf 3396 8192) (.leaf 7492 8192)))) (.node (.node (.leaf 836 4096) (.leaf 2884 4096)) (.node (.node (.node (.node (.node (.node (.leaf 1860 131072) (.node (.leaf 67396 262144) (.leaf 198468 262144))) (.leaf 34628 65536)) (.node (.leaf 18244 65536) (.leaf 51012 65536))) (.node (.leaf 10052 32768) (.leaf 26436 32768))) (.leaf 5956 8192)) (.node (.leaf 3908 8192) (.leaf 8004 8192)))))) (.node (.node (.node (.leaf 196 2048) (.leaf 1220 2048)) (.leaf 708 1024)) (.node (.node (.node (.node (.node (.leaf 452 16384) (.leaf 8644 16384)) (.leaf 4548 8192)) (.leaf 2500 4096)) (.leaf 1476 2048)) (.node (.node (.leaf 964 4096) (.leaf 3012 4096)) (.leaf 1988 2048)))))) (.node (.node (.node (.node (.leaf 36 1024) (.node (.leaf 548 2048) (.leaf 1572 2048))) (.node (.node (.node (.leaf 292 4096) (.leaf 2340 4096)) (.leaf 1316 2048)) (.leaf 804 1024))) (.node (.node (.node (.node (.leaf 164 4096) (.leaf 2212 4096)) (.node (.node (.node (.node (.leaf 1188 32768) (.node (.leaf 17572 65536) (.leaf 50340 65536))) (.leaf 9380 16384)) (.leaf 5284 8192)) (.node (.node (.leaf 3236 16384) (.node (.leaf 11428 32768) (.node (.leaf 27812 65536) (.leaf 60580 65536)))) (.leaf 7332 8192)))) (.leaf 676 1024)) (.node (.leaf 420 1024) (.node (.leaf 932 2048) (.node (.node (.leaf 1956 8192) (.leaf 6052 8192)) (.leaf 4004 4096)))))) (.node (.node (.node (.node (.node (.leaf 100 4096) (.node (.node (.node (.leaf 2148 32768) (.leaf 18532 32768)) (.node (.node (.leaf 10340 65536) (.leaf 43108 65536)) (.leaf 26724 32768))) (.node (.leaf 6244 16384) (.node (.leaf 14436 32768) (.leaf 30820 32768))))) (.node (.node (.node (.node (.node (.leaf 1124 65536) (.leaf 33892 65536)) (.leaf 17508 32768)) (.node (.node (.leaf 9316 65536) (.leaf 42084 65536)) (.leaf 25700 32768))) (.node (.node (.node (.leaf 5220 65536) (.leaf 37988 65536)) (.node (.node (.leaf 21604 131072) (.leaf 87140 131072)) (.node (.leaf 54372 131072) (.node (.leaf 119908 262144) (.leaf 250980 262144))))) (.leaf 13412 16384))) (.leaf 3172 4096))) (.node (.node (.leaf 612 4096) (.leaf 2660 4096)) (.leaf 1636 2048))) (.node (.node (.leaf 356 2048) (.node (.node (.node (.leaf 1380 16384) (.node (.node (.leaf 9572 65536) (.node (.leaf 42340 131072) (.leaf 107876 131072))) (.leaf 25956 32768))) (.node (.node (.node (.leaf 5476 65536) (.node (.leaf 38244 131072) (.leaf 103780 131072))) (.leaf 21860 32768)) (.node (.leaf 13668 32768) (.leaf 30052 32768)))) (.node (.node (.leaf 3428 16384) (.leaf 11620 16384)) (.leaf 7524 8192)))) (.node (.leaf 868 2048) (.leaf 1892 2048)))) (.node (.leaf 228 512) (.node (.node (.leaf 484 2048) (.leaf 1508 2048)) (.leaf 996 1024))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check04 : coverTrie04.check 4 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie04_cylinders :
    coverTrie04.cylinders =
      leavesGroup04.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup04_shape :
    (leavesGroup04.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup04, leavesGlobal04_01, leavesGlobal04_02, leavesGlobal04_03, leavesGlobal04_04, List.all_append,
    leavesGlobal_shape_of leavesChunk04_01_shape.2 table04_01_shape,
    leavesGlobal_shape_of leavesChunk04_02_shape.2 table04_02_shape,
    leavesGlobal_shape_of leavesChunk04_03_shape.2 table04_03_shape,
    leavesGlobal_shape_of leavesChunk04_04_shape.2 table04_04_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global04 :
    (leavesGroup04.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup04, List.all_append,
    leavesGlobal04_01_all endsAt endsAt_natAbs table04_01_endsAt,
    leavesGlobal04_02_all endsAt endsAt_natAbs table04_02_endsAt,
    leavesGlobal04_03_all endsAt endsAt_natAbs table04_03_endsAt,
    leavesGlobal04_04_all endsAt endsAt_natAbs table04_04_endsAt, Bool.and_self]

theorem path_all_group04 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 4) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie04) (r := 4)
      (d := 5) (z := z) trie_check04 hz
  rw [coverTrie04_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup04_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global04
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

#print axioms trie_check04
#print axioms coverTrie04_cylinders
#print axioms leavesGroup04_shape
#print axioms all_leaves_global04
#print axioms path_all_group04

end R329Forest
