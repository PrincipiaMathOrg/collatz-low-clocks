/- R329 forest cover group 1 (z % 32 = 1):
   472 leaves in 10 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group01Part1
import Collatz.Community.Ledger.R329Group01Part2
import Collatz.Community.Ledger.R329Group01Part3
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup01 : List (Nat × Nat × List Int) :=
  leavesGlobal01_01 ++
  leavesGlobal01_02 ++
  leavesGlobal01_03 ++
  leavesGlobal01_04 ++
  leavesGlobal01_05 ++
  leavesGlobal01_06 ++
  leavesGlobal01_07 ++
  leavesGlobal01_08 ++
  leavesGlobal01_09 ++
  leavesGlobal01_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie01 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1 32768) (.node (.leaf 16385 65536) (.node (.leaf 49153 131072) (.leaf 114689 131072)))) (.leaf 8193 16384)) (.leaf 4097 8192)) (.leaf 2049 4096)) (.node (.node (.node (.leaf 1025 16384) (.node (.leaf 9217 32768) (.node (.leaf 25601 65536) (.leaf 58369 65536)))) (.leaf 5121 8192)) (.leaf 3073 4096))) (.leaf 513 1024)) (.leaf 257 512)) (.node (.node (.node (.node (.node (.node (.leaf 129 16384) (.node (.node (.leaf 8321 65536) (.leaf 41089 65536)) (.leaf 24705 32768))) (.leaf 4225 8192)) (.leaf 2177 4096)) (.node (.node (.node (.leaf 1153 16384) (.leaf 9345 16384)) (.node (.leaf 5249 16384) (.node (.node (.node (.node (.node (.leaf 13441 524288) (.leaf 275585 524288)) (.leaf 144513 262144)) (.leaf 78977 131072)) (.node (.node (.leaf 46209 262144) (.node (.leaf 177281 524288) (.leaf 439425 524288))) (.leaf 111745 131072))) (.node (.leaf 29825 65536) (.node (.leaf 62593 131072) (.leaf 128129 131072)))))) (.node (.node (.node (.leaf 3201 32768) (.node (.leaf 19585 65536) (.node (.node (.leaf 52353 262144) (.leaf 183425 262144)) (.leaf 117889 131072)))) (.node (.node (.leaf 11393 65536) (.leaf 44161 65536)) (.node (.leaf 27777 65536) (.leaf 60545 65536)))) (.node (.node (.node (.node (.leaf 7297 131072) (.leaf 72833 131072)) (.leaf 40065 65536)) (.leaf 23681 32768)) (.node (.leaf 15489 32768) (.node (.leaf 31873 65536) (.leaf 64641 65536))))))) (.node (.node (.node (.leaf 641 8192) (.leaf 4737 8192)) (.node (.leaf 2689 8192) (.leaf 6785 8192))) (.node (.node (.node (.leaf 1665 16384) (.node (.node (.leaf 9857 65536) (.leaf 42625 65536)) (.leaf 26241 32768))) (.node (.leaf 5761 16384) (.leaf 13953 16384))) (.node (.leaf 3713 8192) (.node (.leaf 7809 16384) (.node (.leaf 16001 32768) (.leaf 32385 32768))))))) (.node (.node (.node (.leaf 385 4096) (.node (.node (.node (.leaf 2433 32768) (.node (.node (.leaf 18817 131072) (.leaf 84353 131072)) (.node (.leaf 51585 131072) (.leaf 117121 131072)))) (.node (.node (.node (.node (.leaf 10625 262144) (.leaf 141697 262144)) (.leaf 76161 131072)) (.leaf 43393 65536)) (.leaf 27009 32768))) (.node (.node (.node (.leaf 6529 65536) (.node (.leaf 39297 131072) (.leaf 104833 131072))) (.leaf 22913 32768)) (.node (.leaf 14721 32768) (.leaf 31105 32768))))) (.node (.leaf 1409 4096) (.node (.node (.node (.leaf 3457 32768) (.node (.leaf 19841 65536) (.node (.leaf 52609 131072) (.leaf 118145 131072)))) (.node (.node (.leaf 11649 65536) (.leaf 44417 65536)) (.node (.node (.leaf 28033 131072) (.leaf 93569 131072)) (.leaf 60801 65536)))) (.leaf 7553 8192)))) (.node (.leaf 897 2048) (.leaf 1921 2048))))) (.node (.node (.node (.node (.node (.leaf 65 4096) (.node (.leaf 2113 8192) (.leaf 6209 8192))) (.node (.node (.leaf 1089 8192) (.leaf 5185 8192)) (.leaf 3137 4096))) (.leaf 577 1024)) (.node (.node (.node (.node (.leaf 321 8192) (.leaf 4417 8192)) (.leaf 2369 4096)) (.node (.node (.leaf 1345 8192) (.leaf 5441 8192)) (.leaf 3393 4096))) (.node (.node (.node (.leaf 833 8192) (.leaf 4929 8192)) (.node (.leaf 2881 8192) (.leaf 6977 8192))) (.leaf 1857 2048)))) (.node (.node (.node (.node (.node (.node (.leaf 193 16384) (.leaf 8385 16384)) (.leaf 4289 8192)) (.leaf 2241 4096)) (.leaf 1217 2048)) (.node (.node (.leaf 705 4096) (.leaf 2753 4096)) (.leaf 1729 2048))) (.node (.leaf 449 1024) (.node (.node (.leaf 961 4096) (.node (.leaf 3009 8192) (.leaf 7105 8192))) (.node (.node (.leaf 1985 8192) (.leaf 6081 8192)) (.leaf 4033 4096))))))) (.node (.node (.node (.node (.node (.node (.leaf 33 4096) (.leaf 2081 4096)) (.node (.leaf 1057 4096) (.leaf 3105 4096))) (.node (.leaf 545 2048) (.node (.leaf 1569 4096) (.node (.node (.leaf 3617 16384) (.leaf 11809 16384)) (.node (.node (.leaf 7713 32768) (.node (.node (.node (.node (.leaf 24097 524288) (.node (.leaf 286241 1048576) (.leaf 810529 1048576))) (.leaf 155169 262144)) (.leaf 89633 131072)) (.leaf 56865 65536))) (.node (.leaf 15905 32768) (.node (.node (.leaf 32289 131072) (.leaf 97825 131072)) (.leaf 65057 65536)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 289 131072) (.leaf 65825 131072)) (.leaf 33057 65536)) (.node (.leaf 16673 65536) (.leaf 49441 65536))) (.node (.leaf 8481 32768) (.node (.leaf 24865 65536) (.leaf 57633 65536)))) (.node (.node (.leaf 4385 32768) (.node (.leaf 20769 65536) (.leaf 53537 65536))) (.leaf 12577 16384))) (.node (.node (.node (.node (.leaf 2337 65536) (.leaf 35105 65536)) (.leaf 18721 32768)) (.leaf 10529 16384)) (.node (.node (.leaf 6433 32768) (.leaf 22817 32768)) (.leaf 14625 16384)))) (.node (.node (.leaf 1313 8192) (.node (.node (.leaf 5409 32768) (.node (.leaf 21793 65536) (.leaf 54561 65536))) (.node (.leaf 13601 32768) (.leaf 29985 32768)))) (.node (.node (.leaf 3361 16384) (.leaf 11553 16384)) (.node (.leaf 7457 16384) (.node (.leaf 15649 32768) (.leaf 32033 32768)))))) (.node (.node (.node (.leaf 801 8192) (.node (.node (.leaf 4897 32768) (.node (.node (.leaf 21281 131072) (.leaf 86817 131072)) (.leaf 54049 65536))) (.node (.leaf 13089 32768) (.node (.leaf 29473 65536) (.node (.leaf 62241 131072) (.leaf 127777 131072)))))) (.node (.node (.node (.node (.node (.leaf 2849 131072) (.leaf 68385 131072)) (.leaf 35617 65536)) (.node (.leaf 19233 65536) (.leaf 52001 65536))) (.leaf 11041 16384)) (.leaf 6945 8192))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1825 262144) (.leaf 132897 262144)) (.leaf 67361 131072)) (.leaf 34593 65536)) (.leaf 18209 32768)) (.leaf 10017 16384)) (.node (.node (.leaf 5921 32768) (.leaf 22305 32768)) (.leaf 14113 16384))) (.leaf 3873 4096))))) (.node (.node (.node (.node (.node (.leaf 161 8192) (.node (.leaf 4257 16384) (.leaf 12449 16384))) (.node (.leaf 2209 8192) (.leaf 6305 8192))) (.node (.node (.node (.leaf 1185 16384) (.node (.leaf 9377 32768) (.leaf 25761 32768))) (.node (.leaf 5281 16384) (.leaf 13473 16384))) (.node (.node (.leaf 3233 16384) (.node (.leaf 11425 32768) (.node (.leaf 27809 65536) (.leaf 60577 65536)))) (.node (.node (.node (.node (.leaf 7329 131072) (.leaf 72865 131072)) (.leaf 40097 65536)) (.node (.node (.node (.node (.leaf 23713 524288) (.leaf 285857 524288)) (.leaf 154785 262144)) (.leaf 89249 131072)) (.leaf 56481 65536))) (.node (.leaf 15521 32768) (.leaf 31905 32768)))))) (.leaf 673 1024)) (.node (.node (.node (.leaf 417 4096) (.leaf 2465 4096)) (.leaf 1441 2048)) (.node (.leaf 929 2048) (.node (.leaf 1953 4096) (.node (.leaf 4001 8192) (.leaf 8097 8192))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 97 32768) (.leaf 16481 32768)) (.node (.node (.leaf 8289 65536) (.leaf 41057 65536)) (.node (.leaf 24673 65536) (.leaf 57441 65536)))) (.node (.node (.leaf 4193 32768) (.leaf 20577 32768)) (.leaf 12385 16384))) (.node (.node (.node (.node (.leaf 2145 65536) (.node (.node (.leaf 34913 262144) (.leaf 165985 262144)) (.node (.leaf 100449 262144) (.leaf 231521 262144)))) (.node (.node (.leaf 18529 131072) (.leaf 84065 131072)) (.leaf 51297 65536))) (.node (.node (.leaf 10337 65536) (.leaf 43105 65536)) (.node (.leaf 26721 65536) (.node (.leaf 59489 131072) (.node (.leaf 125025 262144) (.leaf 256097 262144)))))) (.node (.node (.leaf 6241 32768) (.node (.node (.node (.leaf 22625 262144) (.leaf 153697 262144)) (.node (.leaf 88161 262144) (.leaf 219233 262144))) (.leaf 55393 65536))) (.leaf 14433 16384)))) (.node (.node (.node (.node (.leaf 1121 32768) (.leaf 17505 32768)) (.node (.leaf 9313 32768) (.node (.leaf 25697 65536) (.node (.node (.leaf 58465 262144) (.leaf 189537 262144)) (.leaf 124001 131072))))) (.node (.node (.node (.node (.node (.node (.leaf 5217 524288) (.leaf 267361 524288)) (.leaf 136289 262144)) (.leaf 70753 131072)) (.leaf 37985 65536)) (.node (.leaf 21601 65536) (.node (.leaf 54369 131072) (.node (.leaf 119905 262144) (.leaf 250977 262144))))) (.node (.node (.leaf 13409 65536) (.leaf 46177 65536)) (.leaf 29793 32768)))) (.leaf 3169 4096))) (.node (.node (.leaf 609 4096) (.node (.leaf 2657 8192) (.leaf 6753 8192))) (.node (.node (.node (.leaf 1633 16384) (.leaf 9825 16384)) (.node (.node (.leaf 5729 32768) (.leaf 22113 32768)) (.node (.node (.node (.node (.leaf 13921 262144) (.node (.leaf 144993 524288) (.leaf 407137 524288))) (.leaf 79457 131072)) (.leaf 46689 65536)) (.node (.node (.node (.node (.leaf 30305 524288) (.node (.leaf 292449 1048576) (.leaf 816737 1048576))) (.node (.leaf 161377 524288) (.leaf 423521 524288))) (.leaf 95841 131072)) (.leaf 63073 65536))))) (.node (.node (.node (.leaf 3681 32768) (.node (.leaf 20065 65536) (.node (.node (.node (.leaf 52833 524288) (.leaf 314977 524288)) (.leaf 183905 262144)) (.leaf 118369 131072)))) (.node (.node (.leaf 11873 65536) (.leaf 44641 65536)) (.leaf 28257 32768))) (.node (.node (.leaf 7777 32768) (.node (.node (.leaf 24161 131072) (.node (.leaf 89697 262144) (.node (.leaf 220769 524288) (.leaf 482913 524288)))) (.leaf 56929 65536))) (.node (.leaf 15969 32768) (.node (.node (.node (.leaf 32353 262144) (.node (.leaf 163425 524288) (.node (.leaf 425569 1048576) (.leaf 949857 1048576)))) (.leaf 97889 131072)) (.node (.leaf 65121 131072) (.leaf 130657 131072))))))))) (.node (.node (.node (.node (.leaf 353 8192) (.node (.node (.leaf 4449 32768) (.node (.leaf 20833 65536) (.leaf 53601 65536))) (.node (.leaf 12641 32768) (.node (.node (.leaf 29025 131072) (.leaf 94561 131072)) (.leaf 61793 65536))))) (.leaf 2401 4096)) (.node (.node (.node (.leaf 1377 16384) (.node (.node (.leaf 9569 65536) (.leaf 42337 65536)) (.node (.leaf 25953 65536) (.node (.node (.leaf 58721 262144) (.leaf 189793 262144)) (.node (.leaf 124257 262144) (.leaf 255329 262144)))))) (.leaf 5473 8192)) (.leaf 3425 4096))) (.node (.node (.leaf 865 4096) (.node (.node (.node (.leaf 2913 32768) (.node (.leaf 19297 65536) (.leaf 52065 65536))) (.node (.node (.node (.leaf 11105 131072) (.node (.leaf 76641 262144) (.node (.leaf 207713 524288) (.node (.leaf 469857 1048576) (.leaf 994145 1048576))))) (.leaf 43873 65536)) (.node (.leaf 27489 65536) (.node (.leaf 60257 131072) (.leaf 125793 131072))))) (.node (.node (.node (.node (.leaf 7009 131072) (.leaf 72545 131072)) (.leaf 39777 65536)) (.leaf 23393 32768)) (.node (.node (.leaf 15201 65536) (.leaf 47969 65536)) (.node (.node (.leaf 31585 131072) (.leaf 97121 131072)) (.node (.node (.leaf 64353 262144) (.leaf 195425 262144)) (.node (.leaf 129889 262144) (.leaf 260961 262144)))))))) (.node (.node (.node (.leaf 1889 16384) (.node (.leaf 10081 32768) (.leaf 26465 32768))) (.leaf 5985 8192)) (.node (.node (.node (.leaf 3937 32768) (.node (.node (.node (.leaf 20321 262144) (.leaf 151393 262144)) (.node (.leaf 85857 262144) (.leaf 216929 262144))) (.node (.leaf 53089 131072) (.leaf 118625 131072)))) (.node (.leaf 12129 32768) (.node (.leaf 28513 65536) (.node (.leaf 61281 131072) (.leaf 126817 131072))))) (.node (.node (.leaf 8033 32768) (.leaf 24417 32768)) (.node (.node (.node (.node (.leaf 16225 262144) (.leaf 147297 262144)) (.leaf 81761 131072)) (.leaf 48993 65536)) (.node (.leaf 32609 65536) (.node (.leaf 65377 131072) (.leaf 130913 131072)))))))))) (.node (.node (.node (.node (.leaf 225 4096) (.node (.node (.leaf 2273 16384) (.leaf 10465 16384)) (.node (.node (.node (.leaf 6369 65536) (.leaf 39137 65536)) (.leaf 22753 32768)) (.node (.node (.leaf 14561 65536) (.leaf 47329 65536)) (.node (.node (.leaf 30945 131072) (.leaf 96481 131072)) (.leaf 63713 65536)))))) (.node (.node (.node (.node (.leaf 1249 32768) (.leaf 17633 32768)) (.node (.leaf 9441 32768) (.node (.leaf 25825 65536) (.leaf 58593 65536)))) (.node (.leaf 5345 16384) (.node (.node (.leaf 13537 65536) (.node (.node (.node (.leaf 46305 524288) (.leaf 308449 524288)) (.leaf 177377 262144)) (.leaf 111841 131072))) (.node (.leaf 29921 65536) (.node (.leaf 62689 131072) (.leaf 128225 131072)))))) (.node (.node (.node (.node (.leaf 3297 65536) (.leaf 36065 65536)) (.leaf 19681 32768)) (.leaf 11489 16384)) (.node (.node (.node (.node (.leaf 7393 131072) (.leaf 72929 131072)) (.leaf 40161 65536)) (.leaf 23777 32768)) (.node (.node (.node (.leaf 15585 131072) (.leaf 81121 131072)) (.leaf 48353 65536)) (.leaf 31969 32768)))))) (.node (.node (.node (.leaf 737 8192) (.node (.leaf 4833 16384) (.node (.leaf 13025 32768) (.leaf 29409 32768)))) (.node (.leaf 2785 8192) (.leaf 6881 8192))) (.node (.leaf 1761 4096) (.leaf 3809 4096)))) (.node (.node (.leaf 481 2048) (.node (.node (.node (.node (.leaf 1505 32768) (.node (.leaf 17889 65536) (.node (.leaf 50657 131072) (.leaf 116193 131072)))) (.node (.leaf 9697 32768) (.node (.node (.leaf 26081 131072) (.node (.leaf 91617 262144) (.leaf 222689 262144))) (.leaf 58849 65536)))) (.node (.node (.leaf 5601 32768) (.node (.leaf 21985 65536) (.leaf 54753 65536))) (.leaf 13793 16384))) (.node (.leaf 3553 8192) (.node (.node (.leaf 7649 32768) (.leaf 24033 32768)) (.node (.leaf 15841 32768) (.node (.leaf 32225 65536) (.leaf 64993 65536))))))) (.node (.node (.leaf 993 4096) (.node (.node (.leaf 3041 16384) (.leaf 11233 16384)) (.node (.leaf 7137 16384) (.node (.leaf 15329 32768) (.node (.leaf 31713 65536) (.leaf 64481 65536)))))) (.node (.node (.node (.leaf 2017 16384) (.leaf 10209 16384)) (.leaf 6113 8192)) (.node (.leaf 4065 8192) (.leaf 8161 8192)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check01 : coverTrie01.check 1 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie01_cylinders :
    coverTrie01.cylinders =
      leavesGroup01.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup01_shape :
    (leavesGroup01.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup01, leavesGlobal01_01, leavesGlobal01_02, leavesGlobal01_03, leavesGlobal01_04, leavesGlobal01_05, leavesGlobal01_06, leavesGlobal01_07, leavesGlobal01_08, leavesGlobal01_09, leavesGlobal01_10, List.all_append,
    leavesGlobal_shape_of leavesChunk01_01_shape.2 table01_01_shape,
    leavesGlobal_shape_of leavesChunk01_02_shape.2 table01_02_shape,
    leavesGlobal_shape_of leavesChunk01_03_shape.2 table01_03_shape,
    leavesGlobal_shape_of leavesChunk01_04_shape.2 table01_04_shape,
    leavesGlobal_shape_of leavesChunk01_05_shape.2 table01_05_shape,
    leavesGlobal_shape_of leavesChunk01_06_shape.2 table01_06_shape,
    leavesGlobal_shape_of leavesChunk01_07_shape.2 table01_07_shape,
    leavesGlobal_shape_of leavesChunk01_08_shape.2 table01_08_shape,
    leavesGlobal_shape_of leavesChunk01_09_shape.2 table01_09_shape,
    leavesGlobal_shape_of leavesChunk01_10_shape.2 table01_10_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global01 :
    (leavesGroup01.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup01, List.all_append,
    leavesGlobal01_01_all endsAt endsAt_natAbs table01_01_endsAt,
    leavesGlobal01_02_all endsAt endsAt_natAbs table01_02_endsAt,
    leavesGlobal01_03_all endsAt endsAt_natAbs table01_03_endsAt,
    leavesGlobal01_04_all endsAt endsAt_natAbs table01_04_endsAt,
    leavesGlobal01_05_all endsAt endsAt_natAbs table01_05_endsAt,
    leavesGlobal01_06_all endsAt endsAt_natAbs table01_06_endsAt,
    leavesGlobal01_07_all endsAt endsAt_natAbs table01_07_endsAt,
    leavesGlobal01_08_all endsAt endsAt_natAbs table01_08_endsAt,
    leavesGlobal01_09_all endsAt endsAt_natAbs table01_09_endsAt,
    leavesGlobal01_10_all endsAt endsAt_natAbs table01_10_endsAt, Bool.and_self]

theorem path_all_group01 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 1) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie01) (r := 1)
      (d := 5) (z := z) trie_check01 hz
  rw [coverTrie01_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup01_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global01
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

#print axioms trie_check01
#print axioms coverTrie01_cylinders
#print axioms leavesGroup01_shape
#print axioms all_leaves_global01
#print axioms path_all_group01

end R329Forest
