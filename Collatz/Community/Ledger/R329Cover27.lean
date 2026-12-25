/- R329 forest cover group 27 (z % 32 = 27):
   242 leaves in 5 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group27Part1
import Collatz.Community.Ledger.R329Group27Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup27 : List (Nat × Nat × List Int) :=
  leavesGlobal27_01 ++
  leavesGlobal27_02 ++
  leavesGlobal27_03 ++
  leavesGlobal27_04 ++
  leavesGlobal27_05

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie27 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf 27 4096) (.node (.node (.leaf 2075 16384) (.leaf 10267 16384)) (.leaf 6171 8192))) (.leaf 1051 2048)) (.node (.node (.node (.node (.leaf 539 16384) (.leaf 8731 16384)) (.leaf 4635 8192)) (.leaf 2587 4096)) (.node (.node (.node (.leaf 1563 16384) (.leaf 9755 16384)) (.node (.node (.leaf 5659 32768) (.leaf 22043 32768)) (.node (.leaf 13851 32768) (.leaf 30235 32768)))) (.node (.leaf 3611 8192) (.leaf 7707 8192))))) (.node (.node (.node (.node (.node (.leaf 283 16384) (.node (.leaf 8475 32768) (.leaf 24859 32768))) (.node (.node (.leaf 4379 32768) (.leaf 20763 32768)) (.leaf 12571 16384))) (.node (.node (.leaf 2331 16384) (.leaf 10523 16384)) (.leaf 6427 8192))) (.node (.node (.node (.node (.leaf 1307 32768) (.leaf 17691 32768)) (.node (.leaf 9499 32768) (.leaf 25883 32768))) (.node (.node (.node (.leaf 5403 65536) (.leaf 38171 65536)) (.leaf 21787 32768)) (.node (.leaf 13595 32768) (.leaf 29979 32768)))) (.node (.node (.node (.leaf 3355 32768) (.leaf 19739 32768)) (.node (.node (.leaf 11547 65536) (.leaf 44315 65536)) (.leaf 27931 32768))) (.node (.leaf 7451 16384) (.node (.node (.node (.leaf 15643 131072) (.node (.node (.leaf 81179 524288) (.node (.leaf 343323 1048576) (.leaf 867611 1048576))) (.leaf 212251 262144))) (.leaf 48411 65536)) (.node (.node (.leaf 32027 131072) (.leaf 97563 131072)) (.leaf 64795 65536))))))) (.node (.node (.node (.leaf 795 8192) (.leaf 4891 8192)) (.leaf 2843 4096)) (.leaf 1819 2048)))) (.node (.node (.node (.node (.node (.leaf 155 8192) (.node (.leaf 4251 16384) (.leaf 12443 16384))) (.node (.node (.leaf 2203 16384) (.leaf 10395 16384)) (.leaf 6299 8192))) (.leaf 1179 2048)) (.node (.node (.leaf 667 4096) (.leaf 2715 4096)) (.leaf 1691 2048))) (.node (.node (.node (.node (.node (.node (.node (.leaf 411 65536) (.leaf 33179 65536)) (.node (.leaf 16795 65536) (.leaf 49563 65536))) (.node (.leaf 8603 32768) (.leaf 24987 32768))) (.node (.leaf 4507 16384) (.node (.leaf 12699 32768) (.leaf 29083 32768)))) (.node (.node (.node (.leaf 2459 32768) (.leaf 18843 32768)) (.leaf 10651 16384)) (.leaf 6555 8192))) (.node (.node (.node (.node (.leaf 1435 32768) (.leaf 17819 32768)) (.leaf 9627 16384)) (.leaf 5531 8192)) (.node (.node (.leaf 3483 16384) (.leaf 11675 16384)) (.node (.leaf 7579 16384) (.node (.leaf 15771 32768) (.leaf 32155 32768)))))) (.node (.node (.node (.node (.leaf 923 16384) (.node (.node (.leaf 9115 65536) (.node (.leaf 41883 131072) (.leaf 107419 131072))) (.leaf 25499 32768))) (.leaf 5019 8192)) (.node (.leaf 2971 8192) (.node (.leaf 7067 16384) (.leaf 15259 16384)))) (.node (.node (.node (.node (.node (.leaf 1947 65536) (.leaf 34715 65536)) (.leaf 18331 32768)) (.leaf 10139 16384)) (.node (.node (.node (.node (.leaf 6043 131072) (.node (.leaf 71579 262144) (.leaf 202651 262144))) (.node (.leaf 38811 131072) (.leaf 104347 131072))) (.leaf 22427 32768)) (.node (.leaf 14235 32768) (.leaf 30619 32768)))) (.node (.node (.node (.leaf 3995 32768) (.node (.leaf 20379 65536) (.node (.leaf 53147 131072) (.node (.leaf 118683 262144) (.leaf 249755 262144))))) (.leaf 12187 16384)) (.node (.node (.leaf 8091 32768) (.node (.node (.node (.leaf 24475 262144) (.leaf 155547 262144)) (.leaf 90011 131072)) (.node (.leaf 57243 131072) (.leaf 122779 131072)))) (.node (.node (.leaf 16283 65536) (.leaf 49051 65536)) (.leaf 32667 32768))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 91 16384) (.node (.node (.leaf 8283 65536) (.leaf 41051 65536)) (.node (.leaf 24667 65536) (.leaf 57435 65536)))) (.node (.leaf 4187 16384) (.node (.node (.leaf 12379 65536) (.leaf 45147 65536)) (.node (.leaf 28763 65536) (.leaf 61531 65536))))) (.node (.node (.node (.leaf 2139 32768) (.node (.leaf 18523 65536) (.node (.node (.leaf 51291 262144) (.leaf 182363 262144)) (.leaf 116827 131072)))) (.leaf 10331 16384)) (.node (.leaf 6235 16384) (.node (.leaf 14427 32768) (.leaf 30811 32768))))) (.leaf 1115 2048)) (.node (.node (.leaf 603 4096) (.leaf 2651 4096)) (.node (.leaf 1627 4096) (.leaf 3675 4096)))) (.leaf 347 512)) (.node (.node (.node (.node (.leaf 219 4096) (.leaf 2267 4096)) (.node (.node (.node (.leaf 1243 16384) (.node (.node (.node (.leaf 9435 131072) (.leaf 74971 131072)) (.leaf 42203 65536)) (.leaf 25819 32768))) (.leaf 5339 8192)) (.node (.leaf 3291 8192) (.node (.leaf 7387 16384) (.leaf 15579 16384))))) (.node (.node (.node (.leaf 731 8192) (.leaf 4827 8192)) (.node (.node (.leaf 2779 16384) (.leaf 10971 16384)) (.leaf 6875 8192))) (.leaf 1755 2048))) (.node (.node (.node (.node (.leaf 475 8192) (.leaf 4571 8192)) (.leaf 2523 4096)) (.node (.node (.node (.node (.leaf 1499 32768) (.leaf 17883 32768)) (.leaf 9691 16384)) (.node (.node (.leaf 5595 32768) (.leaf 21979 32768)) (.node (.leaf 13787 32768) (.node (.leaf 30171 65536) (.leaf 62939 65536))))) (.leaf 3547 4096))) (.leaf 987 1024))))) (.node (.node (.node (.node (.node (.leaf 59 2048) (.leaf 1083 2048)) (.node (.node (.leaf 571 4096) (.leaf 2619 4096)) (.leaf 1595 2048))) (.node (.leaf 315 1024) (.leaf 827 1024))) (.node (.node (.node (.leaf 187 2048) (.leaf 1211 2048)) (.node (.leaf 699 2048) (.leaf 1723 2048))) (.node (.leaf 443 1024) (.node (.node (.node (.leaf 955 8192) (.node (.leaf 5051 16384) (.node (.leaf 13243 32768) (.node (.leaf 29627 65536) (.leaf 62395 65536))))) (.node (.node (.leaf 3003 16384) (.leaf 11195 16384)) (.leaf 7099 8192))) (.node (.node (.node (.leaf 1979 16384) (.leaf 10171 16384)) (.leaf 6075 8192)) (.node (.node (.node (.leaf 4027 32768) (.leaf 20411 32768)) (.leaf 12219 16384)) (.node (.leaf 8123 16384) (.node (.leaf 16315 32768) (.node (.leaf 32699 65536) (.leaf 65467 65536)))))))))) (.node (.node (.leaf 123 512) (.node (.node (.leaf 379 2048) (.leaf 1403 2048)) (.leaf 891 1024))) (.node (.leaf 251 512) (.node (.node (.leaf 507 2048) (.node (.leaf 1531 4096) (.node (.leaf 3579 8192) (.leaf 7675 8192)))) (.node (.node (.node (.node (.node (.leaf 1019 32768) (.node (.node (.leaf 17403 131072) (.node (.leaf 82939 262144) (.node (.leaf 214011 524288) (.leaf 476155 524288)))) (.leaf 50171 65536))) (.leaf 9211 16384)) (.leaf 5115 8192)) (.node (.leaf 3067 8192) (.node (.node (.leaf 7163 32768) (.leaf 23547 32768)) (.node (.node (.node (.leaf 15355 131072) (.leaf 80891 131072)) (.node (.leaf 48123 131072) (.leaf 113659 131072))) (.node (.leaf 31739 65536) (.leaf 64507 65536)))))) (.node (.node (.node (.node (.node (.leaf 2043 65536) (.leaf 34811 65536)) (.leaf 18427 32768)) (.leaf 10235 16384)) (.leaf 6139 8192)) (.node (.leaf 4091 8192) (.node (.node (.leaf 8187 32768) (.leaf 24571 32768)) (.leaf 16379 16384))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check27 : coverTrie27.check 27 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie27_cylinders :
    coverTrie27.cylinders =
      leavesGroup27.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup27_shape :
    (leavesGroup27.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup27, leavesGlobal27_01, leavesGlobal27_02, leavesGlobal27_03, leavesGlobal27_04, leavesGlobal27_05, List.all_append,
    leavesGlobal_shape_of leavesChunk27_01_shape.2 table27_01_shape,
    leavesGlobal_shape_of leavesChunk27_02_shape.2 table27_02_shape,
    leavesGlobal_shape_of leavesChunk27_03_shape.2 table27_03_shape,
    leavesGlobal_shape_of leavesChunk27_04_shape.2 table27_04_shape,
    leavesGlobal_shape_of leavesChunk27_05_shape.2 table27_05_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global27 :
    (leavesGroup27.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup27, List.all_append,
    leavesGlobal27_01_all endsAt endsAt_natAbs table27_01_endsAt,
    leavesGlobal27_02_all endsAt endsAt_natAbs table27_02_endsAt,
    leavesGlobal27_03_all endsAt endsAt_natAbs table27_03_endsAt,
    leavesGlobal27_04_all endsAt endsAt_natAbs table27_04_endsAt,
    leavesGlobal27_05_all endsAt endsAt_natAbs table27_05_endsAt, Bool.and_self]

theorem path_all_group27 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 27) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie27) (r := 27)
      (d := 5) (z := z) trie_check27 hz
  rw [coverTrie27_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup27_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global27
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

#print axioms trie_check27
#print axioms coverTrie27_cylinders
#print axioms leavesGroup27_shape
#print axioms all_leaves_global27
#print axioms path_all_group27

end R329Forest
