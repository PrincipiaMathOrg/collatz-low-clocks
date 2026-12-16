/- R329 forest cover group 17 (z % 32 = 17):
   278 leaves in 6 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group17Part1
import Collatz.Community.Ledger.R329Group17Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup17 : List (Nat × Nat × List Int) :=
  leavesGlobal17_01 ++
  leavesGlobal17_02 ++
  leavesGlobal17_03 ++
  leavesGlobal17_04 ++
  leavesGlobal17_05 ++
  leavesGlobal17_06

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie17 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.leaf 17 2048) (.node (.leaf 1041 4096) (.leaf 3089 4096))) (.leaf 529 1024)) (.node (.node (.leaf 273 2048) (.node (.leaf 1297 4096) (.leaf 3345 4096))) (.node (.leaf 785 2048) (.leaf 1809 2048)))) (.node (.node (.leaf 145 1024) (.node (.node (.node (.node (.node (.leaf 657 32768) (.leaf 17041 32768)) (.leaf 8849 16384)) (.node (.leaf 4753 16384) (.leaf 12945 16384))) (.node (.node (.node (.node (.leaf 2705 65536) (.leaf 35473 65536)) (.leaf 19089 32768)) (.node (.node (.leaf 10897 65536) (.leaf 43665 65536)) (.node (.leaf 27281 65536) (.leaf 60049 65536)))) (.leaf 6801 8192))) (.leaf 1681 2048))) (.node (.node (.node (.leaf 401 4096) (.leaf 2449 4096)) (.leaf 1425 2048)) (.node (.node (.node (.node (.leaf 913 16384) (.leaf 9105 16384)) (.leaf 5009 8192)) (.node (.node (.node (.leaf 2961 32768) (.leaf 19345 32768)) (.node (.node (.leaf 11153 65536) (.leaf 43921 65536)) (.leaf 27537 32768))) (.node (.node (.leaf 7057 32768) (.leaf 23441 32768)) (.leaf 15249 16384)))) (.leaf 1937 2048))))) (.node (.node (.node (.node (.node (.node (.leaf 81 8192) (.node (.node (.leaf 4177 32768) (.leaf 20561 32768)) (.leaf 12369 16384))) (.leaf 2129 4096)) (.node (.node (.leaf 1105 8192) (.leaf 5201 8192)) (.node (.leaf 3153 8192) (.leaf 7249 8192)))) (.node (.node (.node (.node (.node (.node (.leaf 593 65536) (.leaf 33361 65536)) (.node (.node (.leaf 16977 131072) (.node (.node (.leaf 82513 524288) (.leaf 344657 524288)) (.leaf 213585 262144))) (.node (.leaf 49745 131072) (.node (.leaf 115281 262144) (.leaf 246353 262144))))) (.node (.leaf 8785 32768) (.node (.leaf 25169 65536) (.leaf 57937 65536)))) (.node (.leaf 4689 16384) (.leaf 12881 16384))) (.leaf 2641 4096)) (.node (.node (.leaf 1617 8192) (.node (.leaf 5713 16384) (.leaf 13905 16384))) (.node (.leaf 3665 8192) (.node (.node (.node (.leaf 7761 65536) (.leaf 40529 65536)) (.leaf 24145 32768)) (.leaf 15953 16384)))))) (.node (.node (.node (.leaf 337 4096) (.node (.leaf 2385 8192) (.leaf 6481 8192))) (.leaf 1361 2048)) (.node (.node (.node (.leaf 849 8192) (.node (.node (.node (.leaf 4945 65536) (.leaf 37713 65536)) (.leaf 21329 32768)) (.leaf 13137 16384))) (.leaf 2897 4096)) (.node (.leaf 1873 4096) (.leaf 3921 4096))))) (.node (.node (.node (.node (.node (.leaf 209 8192) (.leaf 4305 8192)) (.node (.leaf 2257 8192) (.node (.leaf 6353 16384) (.leaf 14545 16384)))) (.node (.node (.leaf 1233 8192) (.leaf 5329 8192)) (.leaf 3281 4096))) (.node (.node (.leaf 721 4096) (.node (.leaf 2769 8192) (.node (.leaf 6865 16384) (.leaf 15057 16384)))) (.leaf 1745 2048))) (.node (.leaf 465 1024) (.node (.node (.node (.leaf 977 8192) (.node (.node (.leaf 5073 32768) (.leaf 21457 32768)) (.leaf 13265 16384))) (.leaf 3025 4096)) (.node (.leaf 2001 4096) (.node (.node (.node (.leaf 4049 32768) (.node (.leaf 20433 65536) (.leaf 53201 65536))) (.leaf 12241 16384)) (.leaf 8145 8192)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 49 32768) (.node (.node (.leaf 16433 131072) (.leaf 81969 131072)) (.node (.leaf 49201 131072) (.node (.leaf 114737 262144) (.node (.leaf 245809 524288) (.leaf 507953 524288)))))) (.node (.node (.leaf 8241 65536) (.node (.leaf 41009 131072) (.leaf 106545 131072))) (.node (.leaf 24625 65536) (.leaf 57393 65536)))) (.node (.node (.node (.node (.leaf 4145 131072) (.leaf 69681 131072)) (.leaf 36913 65536)) (.leaf 20529 32768)) (.node (.leaf 12337 32768) (.leaf 28721 32768)))) (.node (.node (.leaf 2097 16384) (.node (.leaf 10289 32768) (.node (.leaf 26673 65536) (.leaf 59441 65536)))) (.node (.node (.leaf 6193 32768) (.node (.node (.leaf 22577 131072) (.leaf 88113 131072)) (.leaf 55345 65536))) (.node (.leaf 14385 32768) (.node (.leaf 30769 65536) (.leaf 63537 65536)))))) (.node (.node (.leaf 1073 8192) (.node (.leaf 5169 16384) (.leaf 13361 16384))) (.node (.node (.leaf 3121 16384) (.node (.leaf 11313 32768) (.leaf 27697 32768))) (.leaf 7217 8192)))) (.node (.node (.node (.node (.leaf 561 16384) (.node (.leaf 8753 32768) (.node (.leaf 25137 65536) (.leaf 57905 65536)))) (.leaf 4657 8192)) (.node (.leaf 2609 8192) (.node (.leaf 6705 16384) (.leaf 14897 16384)))) (.node (.leaf 1585 4096) (.node (.node (.leaf 3633 16384) (.leaf 11825 16384)) (.node (.node (.leaf 7729 32768) (.node (.leaf 24113 65536) (.node (.node (.leaf 56881 262144) (.leaf 187953 262144)) (.node (.leaf 122417 262144) (.leaf 253489 262144))))) (.leaf 15921 16384)))))) (.node (.node (.node (.node (.node (.leaf 305 16384) (.leaf 8497 16384)) (.node (.leaf 4401 16384) (.leaf 12593 16384))) (.node (.leaf 2353 8192) (.leaf 6449 8192))) (.node (.node (.node (.leaf 1329 16384) (.node (.node (.node (.node (.leaf 9521 262144) (.leaf 140593 262144)) (.node (.leaf 75057 262144) (.leaf 206129 262144))) (.leaf 42289 65536)) (.node (.node (.leaf 25905 131072) (.leaf 91441 131072)) (.leaf 58673 65536)))) (.node (.node (.node (.leaf 5425 65536) (.leaf 38193 65536)) (.node (.leaf 21809 65536) (.leaf 54577 65536))) (.node (.leaf 13617 32768) (.leaf 30001 32768)))) (.node (.node (.leaf 3377 16384) (.leaf 11569 16384)) (.node (.node (.leaf 7473 32768) (.leaf 23857 32768)) (.node (.leaf 15665 32768) (.leaf 32049 32768)))))) (.node (.leaf 817 2048) (.node (.node (.node (.node (.node (.leaf 1841 65536) (.leaf 34609 65536)) (.leaf 18225 32768)) (.leaf 10033 16384)) (.node (.leaf 5937 16384) (.leaf 14129 16384))) (.node (.node (.node (.node (.leaf 3889 65536) (.leaf 36657 65536)) (.leaf 20273 32768)) (.node (.leaf 12081 32768) (.leaf 28465 32768))) (.node (.leaf 7985 16384) (.leaf 16177 16384))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 177 32768) (.leaf 16561 32768)) (.leaf 8369 16384)) (.leaf 4273 8192)) (.node (.leaf 2225 8192) (.node (.node (.node (.leaf 6321 65536) (.leaf 39089 65536)) (.leaf 22705 32768)) (.leaf 14513 16384)))) (.node (.node (.leaf 1201 8192) (.node (.node (.leaf 5297 32768) (.node (.node (.node (.leaf 21681 262144) (.leaf 152753 262144)) (.node (.leaf 87217 262144) (.leaf 218289 262144))) (.leaf 54449 65536))) (.leaf 13489 16384))) (.node (.leaf 3249 8192) (.node (.leaf 7345 16384) (.leaf 15537 16384))))) (.node (.node (.leaf 689 4096) (.leaf 2737 4096)) (.node (.node (.leaf 1713 8192) (.node (.leaf 5809 16384) (.leaf 14001 16384))) (.leaf 3761 4096)))) (.node (.node (.node (.node (.leaf 433 8192) (.leaf 4529 8192)) (.node (.leaf 2481 8192) (.leaf 6577 8192))) (.node (.node (.leaf 1457 8192) (.node (.leaf 5553 16384) (.leaf 13745 16384))) (.leaf 3505 4096))) (.node (.node (.leaf 945 4096) (.node (.leaf 2993 8192) (.node (.leaf 7089 16384) (.leaf 15281 16384)))) (.node (.node (.node (.leaf 1969 16384) (.node (.leaf 10161 32768) (.leaf 26545 32768))) (.leaf 6065 8192)) (.node (.leaf 4017 8192) (.leaf 8113 8192))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 113 16384) (.leaf 8305 16384)) (.leaf 4209 8192)) (.node (.node (.leaf 2161 16384) (.leaf 10353 16384)) (.leaf 6257 8192))) (.leaf 1137 2048)) (.node (.node (.leaf 625 4096) (.leaf 2673 4096)) (.node (.leaf 1649 4096) (.node (.leaf 3697 8192) (.leaf 7793 8192))))) (.node (.leaf 369 1024) (.node (.leaf 881 2048) (.node (.leaf 1905 4096) (.leaf 3953 4096))))) (.node (.leaf 241 512) (.node (.node (.node (.leaf 497 4096) (.node (.leaf 2545 8192) (.leaf 6641 8192))) (.node (.leaf 1521 4096) (.node (.leaf 3569 8192) (.node (.leaf 7665 16384) (.leaf 15857 16384))))) (.node (.node (.node (.leaf 1009 8192) (.node (.leaf 5105 16384) (.leaf 13297 16384))) (.node (.leaf 3057 8192) (.node (.leaf 7153 16384) (.leaf 15345 16384)))) (.leaf 2033 2048)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check17 : coverTrie17.check 17 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie17_cylinders :
    coverTrie17.cylinders =
      leavesGroup17.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup17_shape :
    (leavesGroup17.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup17, leavesGlobal17_01, leavesGlobal17_02, leavesGlobal17_03, leavesGlobal17_04, leavesGlobal17_05, leavesGlobal17_06, List.all_append,
    leavesGlobal_shape_of leavesChunk17_01_shape.2 table17_01_shape,
    leavesGlobal_shape_of leavesChunk17_02_shape.2 table17_02_shape,
    leavesGlobal_shape_of leavesChunk17_03_shape.2 table17_03_shape,
    leavesGlobal_shape_of leavesChunk17_04_shape.2 table17_04_shape,
    leavesGlobal_shape_of leavesChunk17_05_shape.2 table17_05_shape,
    leavesGlobal_shape_of leavesChunk17_06_shape.2 table17_06_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global17 :
    (leavesGroup17.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup17, List.all_append,
    leavesGlobal17_01_all endsAt endsAt_natAbs table17_01_endsAt,
    leavesGlobal17_02_all endsAt endsAt_natAbs table17_02_endsAt,
    leavesGlobal17_03_all endsAt endsAt_natAbs table17_03_endsAt,
    leavesGlobal17_04_all endsAt endsAt_natAbs table17_04_endsAt,
    leavesGlobal17_05_all endsAt endsAt_natAbs table17_05_endsAt,
    leavesGlobal17_06_all endsAt endsAt_natAbs table17_06_endsAt, Bool.and_self]

theorem path_all_group17 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 17) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie17) (r := 17)
      (d := 5) (z := z) trie_check17 hz
  rw [coverTrie17_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup17_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global17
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

#print axioms trie_check17
#print axioms coverTrie17_cylinders
#print axioms leavesGroup17_shape
#print axioms all_leaves_global17
#print axioms path_all_group17

end R329Forest
