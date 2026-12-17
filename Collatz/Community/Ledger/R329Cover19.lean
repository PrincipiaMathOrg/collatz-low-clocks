/- R329 forest cover group 19 (z % 32 = 19):
   310 leaves in 7 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group19Part1
import Collatz.Community.Ledger.R329Group19Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup19 : List (Nat × Nat × List Int) :=
  leavesGlobal19_01 ++
  leavesGlobal19_02 ++
  leavesGlobal19_03 ++
  leavesGlobal19_04 ++
  leavesGlobal19_05 ++
  leavesGlobal19_06 ++
  leavesGlobal19_07

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie19 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 19 8192) (.leaf 4115 8192)) (.node (.node (.node (.leaf 2067 32768) (.leaf 18451 32768)) (.node (.leaf 10259 32768) (.node (.leaf 26643 65536) (.leaf 59411 65536)))) (.node (.node (.node (.leaf 6163 65536) (.node (.leaf 38931 131072) (.leaf 104467 131072))) (.leaf 22547 32768)) (.leaf 14355 16384)))) (.node (.node (.node (.node (.leaf 1043 32768) (.leaf 17427 32768)) (.leaf 9235 16384)) (.leaf 5139 8192)) (.node (.leaf 3091 8192) (.node (.leaf 7187 16384) (.leaf 15379 16384))))) (.node (.leaf 531 2048) (.node (.node (.node (.node (.node (.leaf 1555 65536) (.node (.leaf 34323 131072) (.node (.leaf 99859 262144) (.leaf 230931 262144)))) (.leaf 17939 32768)) (.leaf 9747 16384)) (.leaf 5651 8192)) (.leaf 3603 4096)))) (.node (.node (.node (.leaf 275 4096) (.leaf 2323 4096)) (.node (.leaf 1299 4096) (.leaf 3347 4096))) (.node (.node (.leaf 787 4096) (.node (.node (.node (.node (.node (.leaf 2835 131072) (.node (.leaf 68371 262144) (.leaf 199443 262144))) (.leaf 35603 65536)) (.leaf 19219 32768)) (.leaf 11027 16384)) (.leaf 6931 8192))) (.node (.node (.node (.node (.leaf 1811 32768) (.node (.leaf 18195 65536) (.node (.leaf 50963 131072) (.leaf 116499 131072)))) (.leaf 10003 16384)) (.leaf 5907 8192)) (.node (.node (.node (.leaf 3859 32768) (.leaf 20243 32768)) (.leaf 12051 16384)) (.node (.node (.node (.leaf 7955 65536) (.leaf 40723 65536)) (.leaf 24339 32768)) (.node (.node (.node (.leaf 16147 131072) (.leaf 81683 131072)) (.leaf 48915 65536)) (.leaf 32531 32768)))))))) (.node (.node (.node (.node (.leaf 147 4096) (.node (.leaf 2195 8192) (.node (.leaf 6291 16384) (.node (.leaf 14483 32768) (.leaf 30867 32768))))) (.node (.node (.leaf 1171 8192) (.leaf 5267 8192)) (.node (.leaf 3219 8192) (.leaf 7315 8192)))) (.node (.leaf 659 2048) (.node (.node (.node (.leaf 1683 16384) (.leaf 9875 16384)) (.leaf 5779 8192)) (.node (.node (.leaf 3731 16384) (.leaf 11923 16384)) (.leaf 7827 8192))))) (.node (.node (.leaf 403 2048) (.leaf 1427 2048)) (.node (.node (.leaf 915 4096) (.leaf 2963 4096)) (.node (.node (.leaf 1939 8192) (.leaf 6035 8192)) (.node (.node (.leaf 3987 16384) (.leaf 12179 16384)) (.node (.leaf 8083 16384) (.leaf 16275 16384)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 83 16384) (.leaf 8275 16384)) (.leaf 4179 8192)) (.node (.leaf 2131 8192) (.node (.leaf 6227 16384) (.leaf 14419 16384)))) (.node (.node (.node (.leaf 1107 16384) (.node (.leaf 9299 32768) (.leaf 25683 32768))) (.node (.node (.leaf 5203 32768) (.leaf 21587 32768)) (.leaf 13395 16384))) (.node (.node (.leaf 3155 16384) (.leaf 11347 16384)) (.node (.node (.leaf 7251 32768) (.leaf 23635 32768)) (.node (.leaf 15443 32768) (.leaf 31827 32768)))))) (.node (.node (.node (.leaf 595 8192) (.node (.leaf 4691 16384) (.leaf 12883 16384))) (.node (.leaf 2643 8192) (.node (.leaf 6739 16384) (.node (.leaf 14931 32768) (.leaf 31315 32768))))) (.node (.node (.node (.node (.leaf 1619 32768) (.leaf 18003 32768)) (.node (.leaf 9811 32768) (.leaf 26195 32768))) (.node (.node (.leaf 5715 32768) (.leaf 22099 32768)) (.node (.node (.leaf 13907 65536) (.leaf 46675 65536)) (.node (.leaf 30291 65536) (.leaf 63059 65536))))) (.leaf 3667 4096)))) (.node (.node (.leaf 339 2048) (.node (.leaf 1363 4096) (.leaf 3411 4096))) (.node (.node (.leaf 851 4096) (.node (.leaf 2899 8192) (.leaf 6995 8192))) (.node (.leaf 1875 4096) (.leaf 3923 4096))))) (.node (.node (.node (.leaf 211 2048) (.leaf 1235 2048)) (.node (.leaf 723 2048) (.node (.leaf 1747 4096) (.node (.leaf 3795 8192) (.leaf 7891 8192))))) (.node (.node (.node (.leaf 467 4096) (.leaf 2515 4096)) (.node (.node (.leaf 1491 8192) (.node (.node (.leaf 5587 32768) (.leaf 21971 32768)) (.node (.leaf 13779 32768) (.node (.leaf 30163 65536) (.leaf 62931 65536))))) (.node (.leaf 3539 8192) (.node (.leaf 7635 16384) (.leaf 15827 16384))))) (.node (.node (.node (.leaf 979 8192) (.leaf 5075 8192)) (.leaf 3027 4096)) (.node (.node (.node (.leaf 2003 16384) (.leaf 10195 16384)) (.leaf 6099 8192)) (.node (.node (.leaf 4051 16384) (.leaf 12243 16384)) (.node (.leaf 8147 16384) (.node (.leaf 16339 32768) (.leaf 32723 32768)))))))))) (.node (.node (.node (.node (.node (.node (.leaf 51 4096) (.node (.node (.leaf 2099 16384) (.leaf 10291 16384)) (.leaf 6195 8192))) (.node (.leaf 1075 4096) (.node (.leaf 3123 8192) (.leaf 7219 8192)))) (.node (.node (.node (.leaf 563 8192) (.node (.leaf 4659 16384) (.leaf 12851 16384))) (.node (.node (.leaf 2611 16384) (.node (.node (.leaf 10803 65536) (.node (.leaf 43571 131072) (.leaf 109107 131072))) (.node (.leaf 27187 65536) (.node (.node (.leaf 59955 262144) (.leaf 191027 262144)) (.leaf 125491 131072))))) (.leaf 6707 8192))) (.node (.node (.leaf 1587 8192) (.node (.leaf 5683 16384) (.leaf 13875 16384))) (.node (.node (.node (.leaf 3635 32768) (.leaf 20019 32768)) (.leaf 11827 16384)) (.leaf 7731 8192))))) (.node (.node (.leaf 307 2048) (.node (.node (.node (.node (.leaf 1331 32768) (.leaf 17715 32768)) (.leaf 9523 16384)) (.node (.leaf 5427 16384) (.leaf 13619 16384))) (.node (.node (.node (.node (.leaf 3379 65536) (.leaf 36147 65536)) (.leaf 19763 32768)) (.node (.node (.leaf 11571 65536) (.leaf 44339 65536)) (.node (.leaf 27955 65536) (.leaf 60723 65536)))) (.leaf 7475 8192)))) (.node (.node (.node (.node (.leaf 819 16384) (.node (.node (.leaf 9011 65536) (.leaf 41779 65536)) (.node (.leaf 25395 65536) (.leaf 58163 65536)))) (.node (.leaf 4915 16384) (.leaf 13107 16384))) (.node (.node (.leaf 2867 16384) (.node (.leaf 11059 32768) (.leaf 27443 32768))) (.leaf 6963 8192))) (.node (.leaf 1843 4096) (.node (.node (.node (.leaf 3891 32768) (.leaf 20275 32768)) (.leaf 12083 16384)) (.node (.leaf 7987 16384) (.leaf 16179 16384))))))) (.node (.node (.node (.node (.leaf 179 4096) (.node (.leaf 2227 8192) (.leaf 6323 8192))) (.leaf 1203 2048)) (.node (.node (.leaf 691 4096) (.leaf 2739 4096)) (.node (.leaf 1715 4096) (.leaf 3763 4096)))) (.node (.leaf 435 1024) (.node (.leaf 947 2048) (.leaf 1971 2048))))) (.node (.node (.node (.node (.node (.node (.leaf 115 8192) (.leaf 4211 8192)) (.leaf 2163 4096)) (.node (.node (.node (.node (.node (.leaf 1139 65536) (.leaf 33907 65536)) (.leaf 17523 32768)) (.leaf 9331 16384)) (.node (.node (.leaf 5235 32768) (.leaf 21619 32768)) (.leaf 13427 16384))) (.leaf 3187 4096))) (.node (.node (.node (.leaf 627 8192) (.node (.leaf 4723 16384) (.leaf 12915 16384))) (.node (.leaf 2675 8192) (.leaf 6771 8192))) (.node (.node (.leaf 1651 8192) (.node (.leaf 5747 16384) (.leaf 13939 16384))) (.leaf 3699 4096)))) (.node (.node (.node (.node (.node (.node (.leaf 371 32768) (.leaf 16755 32768)) (.node (.leaf 8563 32768) (.node (.leaf 24947 65536) (.leaf 57715 65536)))) (.leaf 4467 8192)) (.node (.leaf 2419 8192) (.node (.leaf 6515 16384) (.leaf 14707 16384)))) (.node (.leaf 1395 4096) (.leaf 3443 4096))) (.node (.node (.node (.node (.leaf 883 16384) (.node (.leaf 9075 32768) (.leaf 25459 32768))) (.node (.leaf 4979 16384) (.leaf 13171 16384))) (.node (.node (.leaf 2931 16384) (.node (.node (.leaf 11123 65536) (.node (.leaf 43891 131072) (.leaf 109427 131072))) (.leaf 27507 32768))) (.node (.leaf 7027 16384) (.node (.leaf 15219 32768) (.node (.leaf 31603 65536) (.node (.leaf 64371 131072) (.leaf 129907 131072))))))) (.node (.node (.node (.leaf 1907 16384) (.node (.node (.leaf 10099 65536) (.leaf 42867 65536)) (.leaf 26483 32768))) (.node (.node (.leaf 6003 32768) (.leaf 22387 32768)) (.leaf 14195 16384))) (.node (.leaf 3955 8192) (.leaf 8051 8192)))))) (.node (.node (.node (.node (.leaf 243 4096) (.leaf 2291 4096)) (.leaf 1267 2048)) (.node (.node (.node (.leaf 755 8192) (.node (.leaf 4851 16384) (.leaf 13043 16384))) (.node (.leaf 2803 8192) (.node (.leaf 6899 16384) (.node (.leaf 15091 32768) (.leaf 31475 32768))))) (.node (.leaf 1779 4096) (.node (.leaf 3827 8192) (.node (.leaf 7923 16384) (.leaf 16115 16384)))))) (.node (.node (.node (.node (.leaf 499 8192) (.node (.leaf 4595 16384) (.leaf 12787 16384))) (.node (.node (.leaf 2547 16384) (.leaf 10739 16384)) (.node (.node (.leaf 6643 32768) (.node (.leaf 23027 65536) (.leaf 55795 65536))) (.leaf 14835 16384)))) (.node (.leaf 1523 4096) (.leaf 3571 4096))) (.node (.node (.node (.node (.node (.leaf 1011 32768) (.leaf 17395 32768)) (.leaf 9203 16384)) (.leaf 5107 8192)) (.node (.leaf 3059 8192) (.leaf 7155 8192))) (.node (.leaf 2035 4096) (.leaf 4083 4096))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check19 : coverTrie19.check 19 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie19_cylinders :
    coverTrie19.cylinders =
      leavesGroup19.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup19_shape :
    (leavesGroup19.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup19, leavesGlobal19_01, leavesGlobal19_02, leavesGlobal19_03, leavesGlobal19_04, leavesGlobal19_05, leavesGlobal19_06, leavesGlobal19_07, List.all_append,
    leavesGlobal_shape_of leavesChunk19_01_shape.2 table19_01_shape,
    leavesGlobal_shape_of leavesChunk19_02_shape.2 table19_02_shape,
    leavesGlobal_shape_of leavesChunk19_03_shape.2 table19_03_shape,
    leavesGlobal_shape_of leavesChunk19_04_shape.2 table19_04_shape,
    leavesGlobal_shape_of leavesChunk19_05_shape.2 table19_05_shape,
    leavesGlobal_shape_of leavesChunk19_06_shape.2 table19_06_shape,
    leavesGlobal_shape_of leavesChunk19_07_shape.2 table19_07_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global19 :
    (leavesGroup19.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup19, List.all_append,
    leavesGlobal19_01_all endsAt endsAt_natAbs table19_01_endsAt,
    leavesGlobal19_02_all endsAt endsAt_natAbs table19_02_endsAt,
    leavesGlobal19_03_all endsAt endsAt_natAbs table19_03_endsAt,
    leavesGlobal19_04_all endsAt endsAt_natAbs table19_04_endsAt,
    leavesGlobal19_05_all endsAt endsAt_natAbs table19_05_endsAt,
    leavesGlobal19_06_all endsAt endsAt_natAbs table19_06_endsAt,
    leavesGlobal19_07_all endsAt endsAt_natAbs table19_07_endsAt, Bool.and_self]

theorem path_all_group19 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 19) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie19) (r := 19)
      (d := 5) (z := z) trie_check19 hz
  rw [coverTrie19_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup19_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global19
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

#print axioms trie_check19
#print axioms coverTrie19_cylinders
#print axioms leavesGroup19_shape
#print axioms all_leaves_global19
#print axioms path_all_group19

end R329Forest
