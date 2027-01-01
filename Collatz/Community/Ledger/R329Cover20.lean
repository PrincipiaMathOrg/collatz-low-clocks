/- R329 forest cover group 20 (z % 32 = 20):
   301 leaves in 7 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group20Part1
import Collatz.Community.Ledger.R329Group20Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup20 : List (Nat × Nat × List Int) :=
  leavesGlobal20_01 ++
  leavesGlobal20_02 ++
  leavesGlobal20_03 ++
  leavesGlobal20_04 ++
  leavesGlobal20_05 ++
  leavesGlobal20_06 ++
  leavesGlobal20_07

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie20 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 20 16384) (.node (.node (.node (.leaf 8212 131072) (.node (.node (.leaf 73748 524288) (.leaf 335892 524288)) (.leaf 204820 262144))) (.leaf 40980 65536)) (.node (.leaf 24596 65536) (.leaf 57364 65536)))) (.node (.node (.leaf 4116 32768) (.node (.node (.leaf 20500 131072) (.leaf 86036 131072)) (.node (.leaf 53268 131072) (.leaf 118804 131072)))) (.node (.leaf 12308 32768) (.node (.leaf 28692 65536) (.leaf 61460 65536))))) (.node (.node (.leaf 2068 16384) (.node (.node (.node (.leaf 10260 131072) (.node (.leaf 75796 262144) (.leaf 206868 262144))) (.leaf 43028 65536)) (.leaf 26644 32768))) (.node (.node (.node (.node (.node (.leaf 6164 262144) (.leaf 137236 262144)) (.leaf 71700 131072)) (.node (.leaf 38932 131072) (.leaf 104468 131072))) (.node (.leaf 22548 65536) (.leaf 55316 65536))) (.leaf 14356 16384)))) (.node (.node (.leaf 1044 8192) (.node (.leaf 5140 16384) (.node (.node (.leaf 13332 65536) (.node (.leaf 46100 131072) (.leaf 111636 131072))) (.node (.node (.node (.leaf 29716 262144) (.leaf 160788 262144)) (.node (.node (.leaf 95252 524288) (.leaf 357396 524288)) (.leaf 226324 262144))) (.leaf 62484 65536))))) (.leaf 3092 4096))) (.node (.node (.node (.node (.leaf 532 16384) (.leaf 8724 16384)) (.node (.node (.leaf 4628 32768) (.leaf 21012 32768)) (.node (.leaf 12820 32768) (.leaf 29204 32768)))) (.node (.node (.leaf 2580 16384) (.leaf 10772 16384)) (.leaf 6676 8192))) (.node (.node (.node (.leaf 1556 16384) (.leaf 9748 16384)) (.node (.leaf 5652 16384) (.node (.leaf 13844 32768) (.leaf 30228 32768)))) (.node (.node (.node (.leaf 3604 32768) (.leaf 19988 32768)) (.node (.node (.leaf 11796 65536) (.leaf 44564 65536)) (.leaf 28180 32768))) (.node (.leaf 7700 16384) (.node (.leaf 15892 32768) (.node (.leaf 32276 65536) (.leaf 65044 65536)))))))) (.node (.node (.node (.node (.leaf 276 8192) (.leaf 4372 8192)) (.node (.leaf 2324 8192) (.leaf 6420 8192))) (.node (.node (.leaf 1300 8192) (.leaf 5396 8192)) (.leaf 3348 4096))) (.node (.node (.node (.node (.leaf 788 16384) (.leaf 8980 16384)) (.node (.node (.node (.leaf 4884 65536) (.leaf 37652 65536)) (.node (.leaf 21268 65536) (.leaf 54036 65536))) (.node (.leaf 13076 32768) (.leaf 29460 32768)))) (.node (.leaf 2836 8192) (.leaf 6932 8192))) (.node (.leaf 1812 4096) (.leaf 3860 4096))))) (.node (.node (.node (.node (.node (.leaf 148 8192) (.node (.node (.node (.leaf 4244 65536) (.node (.node (.node (.leaf 37012 524288) (.leaf 299156 524288)) (.leaf 168084 262144)) (.leaf 102548 131072))) (.node (.node (.node (.leaf 20628 262144) (.node (.leaf 151700 524288) (.node (.leaf 413844 1048576) (.node (.leaf 938132 2097152) (.leaf 1986708 2097152))))) (.node (.leaf 86164 262144) (.leaf 217236 262144))) (.node (.leaf 53396 131072) (.node (.node (.leaf 118932 524288) (.leaf 381076 524288)) (.leaf 250004 262144))))) (.node (.leaf 12436 32768) (.leaf 28820 32768)))) (.leaf 2196 4096)) (.node (.node (.node (.leaf 1172 16384) (.node (.leaf 9364 32768) (.leaf 25748 32768))) (.leaf 5268 8192)) (.node (.leaf 3220 8192) (.leaf 7316 8192)))) (.node (.node (.node (.node (.node (.leaf 660 32768) (.node (.leaf 17044 65536) (.leaf 49812 65536))) (.leaf 8852 16384)) (.node (.leaf 4756 16384) (.leaf 12948 16384))) (.node (.node (.leaf 2708 16384) (.node (.leaf 10900 32768) (.leaf 27284 32768))) (.node (.leaf 6804 16384) (.node (.leaf 14996 32768) (.leaf 31380 32768))))) (.node (.leaf 1684 4096) (.leaf 3732 4096)))) (.node (.node (.node (.node (.node (.node (.leaf 404 32768) (.node (.node (.leaf 16788 131072) (.leaf 82324 131072)) (.leaf 49556 65536))) (.leaf 8596 16384)) (.leaf 4500 8192)) (.node (.node (.node (.node (.leaf 2452 65536) (.node (.node (.leaf 35220 262144) (.leaf 166292 262144)) (.node (.leaf 100756 262144) (.node (.leaf 231828 524288) (.leaf 493972 524288))))) (.node (.leaf 18836 65536) (.leaf 51604 65536))) (.node (.leaf 10644 32768) (.node (.node (.leaf 27028 131072) (.leaf 92564 131072)) (.leaf 59796 65536)))) (.node (.leaf 6548 16384) (.leaf 14740 16384)))) (.node (.node (.leaf 1428 8192) (.leaf 5524 8192)) (.leaf 3476 4096))) (.node (.node (.node (.leaf 916 8192) (.node (.leaf 5012 16384) (.node (.leaf 13204 32768) (.node (.leaf 29588 65536) (.node (.leaf 62356 131072) (.leaf 127892 131072)))))) (.leaf 2964 4096)) (.node (.node (.node (.node (.leaf 1940 32768) (.node (.leaf 18324 65536) (.leaf 51092 65536))) (.node (.leaf 10132 32768) (.leaf 26516 32768))) (.node (.leaf 6036 16384) (.node (.leaf 14228 32768) (.leaf 30612 32768)))) (.leaf 3988 4096)))))) (.leaf 84 128)) (.node (.node (.node (.node (.leaf 52 1024) (.node (.node (.leaf 564 4096) (.node (.node (.node (.leaf 2612 32768) (.leaf 18996 32768)) (.node (.leaf 10804 32768) (.node (.leaf 27188 65536) (.leaf 59956 65536)))) (.leaf 6708 8192))) (.node (.node (.node (.node (.node (.node (.leaf 1588 131072) (.leaf 67124 131072)) (.node (.leaf 34356 131072) (.node (.leaf 99892 262144) (.node (.leaf 230964 524288) (.leaf 493108 524288))))) (.leaf 17972 32768)) (.leaf 9780 16384)) (.leaf 5684 8192)) (.node (.leaf 3636 8192) (.node (.node (.leaf 7732 32768) (.leaf 24116 32768)) (.node (.leaf 15924 32768) (.node (.leaf 32308 65536) (.leaf 65076 65536)))))))) (.node (.node (.node (.node (.leaf 308 8192) (.leaf 4404 8192)) (.leaf 2356 4096)) (.node (.leaf 1332 4096) (.node (.leaf 3380 8192) (.leaf 7476 8192)))) (.node (.leaf 820 2048) (.node (.node (.node (.node (.leaf 1844 32768) (.leaf 18228 32768)) (.node (.leaf 10036 32768) (.node (.leaf 26420 65536) (.node (.leaf 59188 131072) (.node (.leaf 124724 262144) (.leaf 255796 262144)))))) (.node (.node (.node (.node (.leaf 5940 131072) (.node (.leaf 71476 262144) (.leaf 202548 262144))) (.node (.leaf 38708 131072) (.leaf 104244 131072))) (.leaf 22324 32768)) (.node (.node (.node (.leaf 14132 131072) (.leaf 79668 131072)) (.leaf 46900 65536)) (.node (.leaf 30516 65536) (.leaf 63284 65536))))) (.node (.node (.node (.leaf 3892 32768) (.leaf 20276 32768)) (.node (.leaf 12084 32768) (.leaf 28468 32768))) (.node (.leaf 7988 16384) (.leaf 16180 16384))))))) (.node (.node (.node (.node (.node (.leaf 180 8192) (.leaf 4276 8192)) (.leaf 2228 4096)) (.node (.leaf 1204 4096) (.leaf 3252 4096))) (.node (.node (.node (.node (.node (.leaf 692 32768) (.node (.node (.leaf 17076 131072) (.node (.leaf 82612 262144) (.node (.leaf 213684 524288) (.leaf 475828 524288)))) (.node (.node (.leaf 49844 262144) (.node (.leaf 180916 524288) (.leaf 443060 524288))) (.leaf 115380 131072)))) (.node (.node (.node (.leaf 8884 131072) (.node (.node (.leaf 74420 524288) (.leaf 336564 524288)) (.leaf 205492 262144))) (.leaf 41652 65536)) (.node (.leaf 25268 65536) (.node (.node (.node (.node (.leaf 58036 1048576) (.node (.node (.node (.node (.leaf 582324 16777216) (.leaf 8970932 16777216)) (.leaf 4776628 8388608)) (.leaf 2679476 4194304)) (.leaf 1630900 2097152))) (.leaf 320180 524288)) (.node (.node (.node (.leaf 189108 2097152) (.node (.node (.leaf 1237684 8388608) (.leaf 5431988 8388608)) (.leaf 3334836 4194304))) (.leaf 713396 1048576)) (.node (.leaf 451252 1048576) (.leaf 975540 1048576)))) (.node (.leaf 123572 262144) (.node (.node (.leaf 254644 1048576) (.leaf 778932 1048576)) (.node (.leaf 516788 1048576) (.node (.leaf 1041076 2097152) (.node (.leaf 2089652 4194304) (.leaf 4186804 4194304)))))))))) (.node (.leaf 4788 16384) (.leaf 12980 16384))) (.node (.node (.node (.leaf 2740 32768) (.node (.leaf 19124 65536) (.node (.leaf 51892 131072) (.leaf 117428 131072)))) (.leaf 10932 16384)) (.node (.node (.leaf 6836 32768) (.leaf 23220 32768)) (.node (.leaf 15028 32768) (.leaf 31412 32768))))) (.node (.leaf 1716 4096) (.node (.node (.node (.leaf 3764 32768) (.node (.leaf 20148 65536) (.leaf 52916 65536))) (.node (.node (.leaf 11956 65536) (.node (.node (.leaf 44724 262144) (.leaf 175796 262144)) (.leaf 110260 131072))) (.leaf 28340 32768))) (.node (.leaf 7860 16384) (.node (.leaf 16052 32768) (.leaf 32436 32768))))))) (.leaf 436 512))) (.node (.node (.node (.leaf 116 1024) (.node (.leaf 628 2048) (.leaf 1652 2048))) (.node (.node (.node (.node (.node (.node (.leaf 372 32768) (.leaf 16756 32768)) (.node (.leaf 8564 32768) (.node (.node (.leaf 24948 131072) (.leaf 90484 131072)) (.leaf 57716 65536)))) (.leaf 4468 8192)) (.leaf 2420 4096)) (.node (.node (.node (.leaf 1396 16384) (.leaf 9588 16384)) (.leaf 5492 8192)) (.node (.leaf 3444 8192) (.leaf 7540 8192)))) (.leaf 884 1024))) (.leaf 244 256))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check20 : coverTrie20.check 20 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie20_cylinders :
    coverTrie20.cylinders =
      leavesGroup20.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup20_shape :
    (leavesGroup20.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup20, leavesGlobal20_01, leavesGlobal20_02, leavesGlobal20_03, leavesGlobal20_04, leavesGlobal20_05, leavesGlobal20_06, leavesGlobal20_07, List.all_append,
    leavesGlobal_shape_of leavesChunk20_01_shape.2 table20_01_shape,
    leavesGlobal_shape_of leavesChunk20_02_shape.2 table20_02_shape,
    leavesGlobal_shape_of leavesChunk20_03_shape.2 table20_03_shape,
    leavesGlobal_shape_of leavesChunk20_04_shape.2 table20_04_shape,
    leavesGlobal_shape_of leavesChunk20_05_shape.2 table20_05_shape,
    leavesGlobal_shape_of leavesChunk20_06_shape.2 table20_06_shape,
    leavesGlobal_shape_of leavesChunk20_07_shape.2 table20_07_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global20 :
    (leavesGroup20.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup20, List.all_append,
    leavesGlobal20_01_all endsAt endsAt_natAbs table20_01_endsAt,
    leavesGlobal20_02_all endsAt endsAt_natAbs table20_02_endsAt,
    leavesGlobal20_03_all endsAt endsAt_natAbs table20_03_endsAt,
    leavesGlobal20_04_all endsAt endsAt_natAbs table20_04_endsAt,
    leavesGlobal20_05_all endsAt endsAt_natAbs table20_05_endsAt,
    leavesGlobal20_06_all endsAt endsAt_natAbs table20_06_endsAt,
    leavesGlobal20_07_all endsAt endsAt_natAbs table20_07_endsAt, Bool.and_self]

theorem path_all_group20 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 20) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie20) (r := 20)
      (d := 5) (z := z) trie_check20 hz
  rw [coverTrie20_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup20_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global20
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

#print axioms trie_check20
#print axioms coverTrie20_cylinders
#print axioms leavesGroup20_shape
#print axioms all_leaves_global20
#print axioms path_all_group20

end R329Forest
