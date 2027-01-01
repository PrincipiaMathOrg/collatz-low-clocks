/- R329 forest cover group 29 (z % 32 = 29):
   571 leaves in 12 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group29Part1
import Collatz.Community.Ledger.R329Group29Part2
import Collatz.Community.Ledger.R329Group29Part3
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup29 : List (Nat × Nat × List Int) :=
  leavesGlobal29_01 ++
  leavesGlobal29_02 ++
  leavesGlobal29_03 ++
  leavesGlobal29_04 ++
  leavesGlobal29_05 ++
  leavesGlobal29_06 ++
  leavesGlobal29_07 ++
  leavesGlobal29_08 ++
  leavesGlobal29_09 ++
  leavesGlobal29_10 ++
  leavesGlobal29_11 ++
  leavesGlobal29_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie29 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.leaf 29 2048) (.leaf 1053 2048)) (.leaf 541 1024)) (.node (.node (.node (.node (.leaf 285 8192) (.leaf 4381 8192)) (.leaf 2333 4096)) (.node (.node (.node (.leaf 1309 16384) (.leaf 9501 16384)) (.leaf 5405 8192)) (.leaf 3357 4096))) (.node (.leaf 797 2048) (.leaf 1821 2048)))) (.node (.leaf 157 512) (.leaf 413 512))) (.node (.node (.node (.node (.leaf 93 2048) (.leaf 1117 2048)) (.node (.node (.node (.leaf 605 8192) (.leaf 4701 8192)) (.leaf 2653 4096)) (.node (.leaf 1629 4096) (.leaf 3677 4096)))) (.node (.leaf 349 1024) (.leaf 861 1024))) (.node (.node (.leaf 221 1024) (.leaf 733 1024)) (.leaf 477 512)))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 61 16384) (.node (.leaf 8253 32768) (.node (.node (.leaf 24637 131072) (.leaf 90173 131072)) (.leaf 57405 65536)))) (.node (.node (.node (.node (.leaf 4157 131072) (.leaf 69693 131072)) (.leaf 36925 65536)) (.node (.leaf 20541 65536) (.node (.node (.leaf 53309 262144) (.node (.leaf 184381 524288) (.leaf 446525 524288))) (.leaf 118845 131072)))) (.node (.leaf 12349 32768) (.node (.leaf 28733 65536) (.node (.node (.node (.leaf 61501 524288) (.leaf 323645 524288)) (.leaf 192573 262144)) (.node (.leaf 127037 262144) (.leaf 258109 262144))))))) (.node (.node (.node (.leaf 2109 32768) (.node (.node (.node (.leaf 18493 262144) (.node (.node (.leaf 149565 1048576) (.leaf 673853 1048576)) (.leaf 411709 524288))) (.leaf 84029 131072)) (.leaf 51261 65536))) (.leaf 10301 16384)) (.node (.node (.node (.leaf 6205 65536) (.node (.node (.leaf 38973 262144) (.leaf 170045 262144)) (.leaf 104509 131072))) (.leaf 22589 32768)) (.node (.node (.leaf 14397 65536) (.leaf 47165 65536)) (.leaf 30781 32768))))) (.node (.leaf 1085 4096) (.node (.node (.node (.leaf 3133 32768) (.node (.leaf 19517 65536) (.leaf 52285 65536))) (.node (.leaf 11325 32768) (.node (.leaf 27709 65536) (.leaf 60477 65536)))) (.leaf 7229 8192)))) (.node (.node (.leaf 573 4096) (.node (.node (.node (.node (.leaf 2621 65536) (.leaf 35389 65536)) (.node (.leaf 19005 65536) (.node (.leaf 51773 131072) (.node (.node (.leaf 117309 524288) (.leaf 379453 524288)) (.leaf 248381 262144))))) (.node (.leaf 10813 32768) (.node (.leaf 27197 65536) (.node (.node (.leaf 59965 262144) (.leaf 191037 262144)) (.node (.leaf 125501 262144) (.leaf 256573 262144)))))) (.node (.node (.node (.node (.leaf 6717 131072) (.leaf 72253 131072)) (.node (.leaf 39485 131072) (.node (.leaf 105021 262144) (.node (.node (.leaf 236093 1048576) (.leaf 760381 1048576)) (.node (.leaf 498237 1048576) (.node (.leaf 1022525 2097152) (.leaf 2071101 2097152))))))) (.node (.node (.leaf 23101 131072) (.node (.leaf 88637 262144) (.leaf 219709 262144))) (.node (.node (.leaf 55869 262144) (.leaf 186941 262144)) (.node (.leaf 121405 262144) (.leaf 252477 262144))))) (.node (.node (.node (.leaf 14909 131072) (.leaf 80445 131072)) (.node (.node (.leaf 47677 262144) (.node (.leaf 178749 524288) (.leaf 440893 524288))) (.node (.leaf 113213 262144) (.leaf 244285 262144)))) (.node (.node (.node (.leaf 31293 262144) (.leaf 162365 262144)) (.leaf 96829 131072)) (.node (.node (.node (.leaf 64061 524288) (.leaf 326205 524288)) (.leaf 195133 262144)) (.node (.leaf 129597 262144) (.node (.leaf 260669 524288) (.node (.leaf 522813 1048576) (.leaf 1047101 1048576)))))))))) (.node (.node (.node (.leaf 1597 16384) (.node (.node (.leaf 9789 65536) (.leaf 42557 65536)) (.leaf 26173 32768))) (.node (.node (.leaf 5693 32768) (.node (.leaf 22077 65536) (.leaf 54845 65536))) (.leaf 13885 16384))) (.node (.node (.leaf 3645 16384) (.leaf 11837 16384)) (.node (.node (.node (.node (.node (.node (.leaf 7741 524288) (.node (.leaf 269885 1048576) (.leaf 794173 1048576))) (.leaf 138813 262144)) (.leaf 73277 131072)) (.node (.leaf 40509 131072) (.node (.node (.node (.leaf 106045 1048576) (.leaf 630333 1048576)) (.leaf 368189 524288)) (.leaf 237117 262144)))) (.node (.leaf 24125 65536) (.node (.leaf 56893 131072) (.node (.leaf 122429 262144) (.leaf 253501 262144))))) (.node (.node (.leaf 15933 65536) (.leaf 48701 65536)) (.node (.node (.leaf 32317 131072) (.node (.leaf 97853 262144) (.leaf 228925 262144))) (.node (.leaf 65085 131072) (.leaf 130621 131072))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 317 131072) (.node (.leaf 65853 262144) (.leaf 196925 262144))) (.node (.leaf 33085 131072) (.leaf 98621 131072))) (.leaf 16701 32768)) (.node (.leaf 8509 32768) (.node (.leaf 24893 65536) (.leaf 57661 65536)))) (.node (.leaf 4413 16384) (.node (.node (.node (.node (.node (.leaf 12605 524288) (.leaf 274749 524288)) (.leaf 143677 262144)) (.leaf 78141 131072)) (.leaf 45373 65536)) (.leaf 28989 32768)))) (.node (.leaf 2365 8192) (.node (.node (.leaf 6461 32768) (.node (.leaf 22845 65536) (.leaf 55613 65536))) (.leaf 14653 16384)))) (.node (.node (.node (.node (.node (.node (.leaf 1341 131072) (.leaf 66877 131072)) (.leaf 34109 65536)) (.node (.node (.leaf 17725 131072) (.leaf 83261 131072)) (.leaf 50493 65536))) (.node (.leaf 9533 32768) (.leaf 25917 32768))) (.node (.leaf 5437 16384) (.node (.node (.node (.leaf 13629 131072) (.leaf 79165 131072)) (.leaf 46397 65536)) (.node (.leaf 30013 65536) (.node (.leaf 62781 131072) (.leaf 128317 131072)))))) (.node (.node (.node (.leaf 3389 32768) (.leaf 19773 32768)) (.leaf 11581 16384)) (.node (.node (.node (.node (.leaf 7485 131072) (.leaf 73021 131072)) (.leaf 40253 65536)) (.node (.leaf 23869 65536) (.node (.leaf 56637 131072) (.leaf 122173 131072)))) (.node (.leaf 15677 32768) (.leaf 32061 32768)))))) (.node (.node (.node (.node (.node (.leaf 829 32768) (.node (.leaf 17213 65536) (.node (.leaf 49981 131072) (.leaf 115517 131072)))) (.node (.node (.leaf 9021 65536) (.leaf 41789 65536)) (.node (.node (.node (.leaf 25405 262144) (.leaf 156477 262144)) (.node (.node (.leaf 90941 524288) (.leaf 353085 524288)) (.leaf 222013 262144))) (.node (.leaf 58173 131072) (.leaf 123709 131072))))) (.node (.node (.leaf 4925 32768) (.leaf 21309 32768)) (.leaf 13117 16384))) (.node (.node (.node (.node (.leaf 2877 65536) (.leaf 35645 65536)) (.node (.node (.leaf 19261 131072) (.leaf 84797 131072)) (.node (.leaf 52029 131072) (.node (.leaf 117565 262144) (.leaf 248637 262144))))) (.node (.node (.node (.leaf 11069 131072) (.node (.leaf 76605 262144) (.leaf 207677 262144))) (.leaf 43837 65536)) (.leaf 27453 32768))) (.node (.node (.leaf 6973 32768) (.leaf 23357 32768)) (.leaf 15165 16384)))) (.node (.node (.leaf 1853 8192) (.leaf 5949 8192)) (.node (.leaf 3901 8192) (.node (.node (.node (.node (.leaf 7997 131072) (.node (.node (.leaf 73533 524288) (.leaf 335677 524288)) (.node (.leaf 204605 524288) (.leaf 466749 524288)))) (.leaf 40765 65536)) (.leaf 24381 32768)) (.node (.node (.leaf 16189 65536) (.node (.leaf 48957 131072) (.leaf 114493 131072))) (.leaf 32573 32768)))))))) (.node (.node (.node (.node (.node (.node (.leaf 189 16384) (.leaf 8381 16384)) (.node (.leaf 4285 16384) (.leaf 12477 16384))) (.node (.node (.node (.node (.leaf 2237 65536) (.leaf 35005 65536)) (.leaf 18621 32768)) (.node (.leaf 10429 32768) (.leaf 26813 32768))) (.node (.node (.node (.node (.leaf 6333 131072) (.node (.leaf 71869 262144) (.node (.leaf 202941 524288) (.node (.leaf 465085 1048576) (.leaf 989373 1048576))))) (.leaf 39101 65536)) (.node (.node (.leaf 22717 131072) (.leaf 88253 131072)) (.node (.leaf 55485 131072) (.node (.leaf 121021 262144) (.leaf 252093 262144))))) (.leaf 14525 16384)))) (.node (.node (.node (.node (.leaf 1213 32768) (.leaf 17597 32768)) (.node (.node (.leaf 9405 65536) (.node (.node (.leaf 42173 262144) (.leaf 173245 262144)) (.leaf 107709 131072))) (.leaf 25789 32768))) (.node (.node (.leaf 5309 32768) (.node (.node (.leaf 21693 131072) (.leaf 87229 131072)) (.leaf 54461 65536))) (.node (.leaf 13501 32768) (.node (.leaf 29885 65536) (.node (.leaf 62653 131072) (.node (.leaf 128189 262144) (.leaf 259261 262144))))))) (.node (.leaf 3261 8192) (.node (.node (.leaf 7357 32768) (.leaf 23741 32768)) (.node (.leaf 15549 32768) (.node (.node (.node (.leaf 31933 262144) (.leaf 163005 262144)) (.node (.leaf 97469 262144) (.leaf 228541 262144))) (.node (.leaf 64701 131072) (.leaf 130237 131072)))))))) (.node (.node (.node (.node (.node (.node (.leaf 701 65536) (.leaf 33469 65536)) (.node (.node (.leaf 17085 131072) (.leaf 82621 131072)) (.leaf 49853 65536))) (.node (.node (.leaf 8893 65536) (.node (.leaf 41661 131072) (.node (.leaf 107197 262144) (.leaf 238269 262144)))) (.leaf 25277 32768))) (.node (.node (.leaf 4797 32768) (.node (.leaf 21181 65536) (.leaf 53949 65536))) (.node (.node (.leaf 12989 65536) (.leaf 45757 65536)) (.leaf 29373 32768)))) (.node (.node (.node (.leaf 2749 32768) (.leaf 19133 32768)) (.node (.node (.leaf 10941 65536) (.node (.node (.node (.leaf 43709 524288) (.leaf 305853 524288)) (.node (.leaf 174781 524288) (.leaf 436925 524288))) (.leaf 109245 131072))) (.node (.leaf 27325 65536) (.node (.leaf 60093 131072) (.leaf 125629 131072))))) (.node (.node (.leaf 6845 32768) (.leaf 23229 32768)) (.leaf 15037 16384)))) (.node (.node (.node (.node (.node (.leaf 1725 65536) (.leaf 34493 65536)) (.leaf 18109 32768)) (.leaf 9917 16384)) (.node (.node (.leaf 5821 32768) (.node (.leaf 22205 65536) (.node (.leaf 54973 131072) (.leaf 120509 131072)))) (.node (.node (.leaf 14013 65536) (.node (.leaf 46781 131072) (.leaf 112317 131072))) (.leaf 30397 32768)))) (.node (.node (.node (.node (.leaf 3773 65536) (.leaf 36541 65536)) (.node (.node (.leaf 20157 131072) (.node (.leaf 85693 262144) (.leaf 216765 262144))) (.leaf 52925 65536))) (.node (.leaf 11965 32768) (.node (.node (.leaf 28349 131072) (.leaf 93885 131072)) (.leaf 61117 65536)))) (.node (.node (.node (.leaf 7869 65536) (.leaf 40637 65536)) (.leaf 24253 32768)) (.leaf 16061 16384)))))) (.node (.node (.node (.node (.node (.node (.leaf 445 32768) (.leaf 16829 32768)) (.node (.leaf 8637 32768) (.leaf 25021 32768))) (.node (.leaf 4541 16384) (.leaf 12733 16384))) (.node (.node (.node (.leaf 2493 32768) (.node (.leaf 18877 65536) (.leaf 51645 65536))) (.node (.leaf 10685 32768) (.node (.leaf 27069 65536) (.leaf 59837 65536)))) (.leaf 6589 8192))) (.node (.node (.node (.node (.node (.leaf 1469 65536) (.node (.leaf 34237 131072) (.leaf 99773 131072))) (.node (.leaf 17853 65536) (.node (.node (.leaf 50621 262144) (.leaf 181693 262144)) (.leaf 116157 131072)))) (.node (.node (.leaf 9661 65536) (.node (.leaf 42429 131072) (.leaf 107965 131072))) (.leaf 26045 32768))) (.node (.node (.node (.leaf 5565 65536) (.leaf 38333 65536)) (.node (.node (.leaf 21949 131072) (.leaf 87485 131072)) (.leaf 54717 65536))) (.node (.node (.leaf 13757 65536) (.leaf 46525 65536)) (.leaf 30141 32768)))) (.node (.node (.leaf 3517 16384) (.node (.leaf 11709 32768) (.node (.node (.leaf 28093 131072) (.leaf 93629 131072)) (.node (.leaf 60861 131072) (.leaf 126397 131072))))) (.node (.node (.leaf 7613 32768) (.node (.node (.node (.node (.leaf 23997 524288) (.leaf 286141 524288)) (.node (.leaf 155069 524288) (.node (.leaf 417213 1048576) (.leaf 941501 1048576)))) (.leaf 89533 131072)) (.leaf 56765 65536))) (.leaf 15805 16384))))) (.node (.node (.node (.node (.leaf 957 16384) (.leaf 9149 16384)) (.node (.node (.leaf 5053 32768) (.leaf 21437 32768)) (.node (.node (.leaf 13245 65536) (.node (.node (.leaf 46013 262144) (.leaf 177085 262144)) (.node (.leaf 111549 262144) (.leaf 242621 262144)))) (.node (.leaf 29629 65536) (.leaf 62397 65536))))) (.node (.leaf 3005 8192) (.node (.node (.leaf 7101 32768) (.node (.leaf 23485 65536) (.node (.leaf 56253 131072) (.leaf 121789 131072)))) (.node (.leaf 15293 32768) (.leaf 31677 32768))))) (.node (.leaf 1981 4096) (.node (.leaf 4029 8192) (.node (.leaf 8125 16384) (.node (.leaf 16317 32768) (.leaf 32701 32768))))))))) (.node (.node (.node (.node (.node (.node (.leaf 125 8192) (.node (.leaf 4221 16384) (.leaf 12413 16384))) (.node (.node (.leaf 2173 16384) (.leaf 10365 16384)) (.leaf 6269 8192))) (.node (.leaf 1149 4096) (.node (.node (.node (.leaf 3197 32768) (.node (.leaf 19581 65536) (.node (.leaf 52349 131072) (.leaf 117885 131072)))) (.node (.node (.leaf 11389 65536) (.leaf 44157 65536)) (.leaf 27773 32768))) (.node (.leaf 7293 16384) (.leaf 15485 16384))))) (.node (.node (.leaf 637 4096) (.node (.leaf 2685 8192) (.node (.leaf 6781 16384) (.leaf 14973 16384)))) (.node (.leaf 1661 4096) (.node (.node (.leaf 3709 16384) (.leaf 11901 16384)) (.leaf 7805 8192))))) (.node (.node (.node (.node (.node (.node (.leaf 381 32768) (.leaf 16765 32768)) (.node (.leaf 8573 32768) (.node (.leaf 24957 65536) (.leaf 57725 65536)))) (.node (.node (.node (.node (.node (.leaf 4477 262144) (.leaf 135549 262144)) (.leaf 70013 131072)) (.leaf 37245 65536)) (.leaf 20861 32768)) (.leaf 12669 16384))) (.node (.node (.leaf 2429 16384) (.leaf 10621 16384)) (.leaf 6525 8192))) (.node (.node (.node (.leaf 1405 16384) (.node (.leaf 9597 32768) (.leaf 25981 32768))) (.node (.leaf 5501 16384) (.node (.node (.leaf 13693 65536) (.node (.node (.leaf 46461 262144) (.leaf 177533 262144)) (.leaf 111997 131072))) (.leaf 30077 32768)))) (.node (.node (.leaf 3453 16384) (.leaf 11645 16384)) (.leaf 7549 8192)))) (.node (.node (.node (.leaf 893 8192) (.node (.leaf 4989 16384) (.node (.leaf 13181 32768) (.leaf 29565 32768)))) (.node (.leaf 2941 8192) (.leaf 7037 8192))) (.node (.leaf 1917 4096) (.node (.leaf 3965 8192) (.node (.node (.leaf 8061 32768) (.leaf 24445 32768)) (.node (.node (.node (.node (.leaf 16253 262144) (.leaf 147325 262144)) (.leaf 81789 131072)) (.leaf 49021 65536)) (.node (.leaf 32637 65536) (.node (.node (.node (.leaf 65405 524288) (.node (.node (.node (.leaf 327549 4194304) (.node (.leaf 2424701 8388608) (.node (.leaf 6619005 16777216) (.leaf 15007613 16777216)))) (.node (.leaf 1376125 4194304) (.node (.node (.node (.leaf 3473277 33554432) (.node (.node (.leaf 20250493 134217728) (.leaf 87359357 134217728)) (.node (.leaf 53804925 134217728) (.leaf 120913789 134217728)))) (.node (.leaf 11861885 33554432) (.leaf 28639101 33554432))) (.leaf 7667581 8388608)))) (.leaf 851837 1048576))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 196477 67108864) (.leaf 33750909 67108864)) (.leaf 16973693 33554432)) (.leaf 8585085 16777216)) (.leaf 4390781 8388608)) (.node (.leaf 2293629 8388608) (.node (.leaf 6487933 16777216) (.leaf 14876541 16777216)))) (.leaf 1245053 2097152)) (.leaf 720765 1048576)) (.leaf 458621 524288))) (.node (.leaf 130941 262144) (.node (.node (.leaf 262013 1048576) (.leaf 786301 1048576)) (.node (.node (.leaf 524157 2097152) (.leaf 1572733 2097152)) (.leaf 1048445 1048576))))))))))))) (.node (.node (.node (.leaf 253 2048) (.node (.node (.leaf 1277 8192) (.node (.leaf 5373 16384) (.node (.leaf 13565 32768) (.leaf 29949 32768)))) (.node (.node (.node (.leaf 3325 32768) (.node (.node (.leaf 19709 131072) (.leaf 85245 131072)) (.node (.leaf 52477 131072) (.node (.leaf 118013 262144) (.leaf 249085 262144))))) (.node (.node (.leaf 11517 65536) (.leaf 44285 65536)) (.leaf 27901 32768))) (.leaf 7421 8192)))) (.node (.node (.leaf 765 4096) (.leaf 2813 4096)) (.node (.node (.leaf 1789 8192) (.node (.leaf 5885 16384) (.node (.leaf 14077 32768) (.leaf 30461 32768)))) (.node (.node (.leaf 3837 16384) (.leaf 12029 16384)) (.leaf 7933 8192))))) (.node (.node (.node (.node (.leaf 509 8192) (.leaf 4605 8192)) (.leaf 2557 4096)) (.node (.leaf 1533 4096) (.node (.leaf 3581 8192) (.leaf 7677 8192)))) (.node (.node (.node (.node (.node (.node (.leaf 1021 65536) (.leaf 33789 65536)) (.node (.node (.node (.leaf 17405 262144) (.node (.leaf 148477 524288) (.leaf 410621 524288))) (.node (.leaf 82941 262144) (.leaf 214013 262144))) (.node (.leaf 50173 131072) (.leaf 115709 131072)))) (.node (.leaf 9213 32768) (.node (.leaf 25597 65536) (.leaf 58365 65536)))) (.leaf 5117 8192)) (.node (.node (.node (.node (.leaf 3069 65536) (.leaf 35837 65536)) (.leaf 19453 32768)) (.leaf 11261 16384)) (.leaf 7165 8192))) (.node (.node (.node (.node (.node (.leaf 2045 65536) (.leaf 34813 65536)) (.leaf 18429 32768)) (.node (.leaf 10237 32768) (.leaf 26621 32768))) (.leaf 6141 8192)) (.node (.node (.leaf 4093 16384) (.node (.leaf 12285 32768) (.node (.leaf 28669 65536) (.leaf 61437 65536)))) (.node (.node (.leaf 8189 32768) (.leaf 24573 32768)) (.leaf 16381 16384))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check29 : coverTrie29.check 29 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie29_cylinders :
    coverTrie29.cylinders =
      leavesGroup29.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup29_shape :
    (leavesGroup29.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup29, leavesGlobal29_01, leavesGlobal29_02, leavesGlobal29_03, leavesGlobal29_04, leavesGlobal29_05, leavesGlobal29_06, leavesGlobal29_07, leavesGlobal29_08, leavesGlobal29_09, leavesGlobal29_10, leavesGlobal29_11, leavesGlobal29_12, List.all_append,
    leavesGlobal_shape_of leavesChunk29_01_shape.2 table29_01_shape,
    leavesGlobal_shape_of leavesChunk29_02_shape.2 table29_02_shape,
    leavesGlobal_shape_of leavesChunk29_03_shape.2 table29_03_shape,
    leavesGlobal_shape_of leavesChunk29_04_shape.2 table29_04_shape,
    leavesGlobal_shape_of leavesChunk29_05_shape.2 table29_05_shape,
    leavesGlobal_shape_of leavesChunk29_06_shape.2 table29_06_shape,
    leavesGlobal_shape_of leavesChunk29_07_shape.2 table29_07_shape,
    leavesGlobal_shape_of leavesChunk29_08_shape.2 table29_08_shape,
    leavesGlobal_shape_of leavesChunk29_09_shape.2 table29_09_shape,
    leavesGlobal_shape_of leavesChunk29_10_shape.2 table29_10_shape,
    leavesGlobal_shape_of leavesChunk29_11_shape.2 table29_11_shape,
    leavesGlobal_shape_of leavesChunk29_12_shape.2 table29_12_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global29 :
    (leavesGroup29.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup29, List.all_append,
    leavesGlobal29_01_all endsAt endsAt_natAbs table29_01_endsAt,
    leavesGlobal29_02_all endsAt endsAt_natAbs table29_02_endsAt,
    leavesGlobal29_03_all endsAt endsAt_natAbs table29_03_endsAt,
    leavesGlobal29_04_all endsAt endsAt_natAbs table29_04_endsAt,
    leavesGlobal29_05_all endsAt endsAt_natAbs table29_05_endsAt,
    leavesGlobal29_06_all endsAt endsAt_natAbs table29_06_endsAt,
    leavesGlobal29_07_all endsAt endsAt_natAbs table29_07_endsAt,
    leavesGlobal29_08_all endsAt endsAt_natAbs table29_08_endsAt,
    leavesGlobal29_09_all endsAt endsAt_natAbs table29_09_endsAt,
    leavesGlobal29_10_all endsAt endsAt_natAbs table29_10_endsAt,
    leavesGlobal29_11_all endsAt endsAt_natAbs table29_11_endsAt,
    leavesGlobal29_12_all endsAt endsAt_natAbs table29_12_endsAt, Bool.and_self]

theorem path_all_group29 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 29) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie29) (r := 29)
      (d := 5) (z := z) trie_check29 hz
  rw [coverTrie29_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup29_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global29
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

#print axioms trie_check29
#print axioms coverTrie29_cylinders
#print axioms leavesGroup29_shape
#print axioms all_leaves_global29
#print axioms path_all_group29

end R329Forest
