import Mathlib

namespace TopMergeHeapCap16000Half

def fullList : List Nat :=
  [32, 48, 56, 80, 96, 144, 160, 176, 188, 208, 224, 248, 252, 288, 304, 312,
   336, 352, 400, 416, 432, 480, 544, 560, 568, 572, 600, 608, 632, 656, 672,
   688, 700, 720, 736, 760, 764, 800, 816, 824, 856, 864, 888, 912, 928, 944,
   992, 1056, 1072, 1080, 1104, 1120, 1144, 1168, 1184, 1200, 1212, 1232,
   1248, 1272, 1312, 1328, 1336, 1340, 1376, 1416, 1420, 1424, 1440, 1456,
   1504, 1568, 1584, 1592, 1596, 1624, 1632, 1680, 1696, 1712, 1724, 1744,
   1760, 1784, 1824, 1840, 1848, 1852, 1888, 1912, 1928, 1936, 1952, 1968,
   2008, 2016]

theorem fullList_length : fullList.length = 96 := by decide

theorem fullList_nodup : fullList.Nodup := by decide

theorem fullList_even_lt : ∀ r ∈ fullList, r % 2 = 0 ∧ r < 2048 := by decide

theorem not_mem_772 : 772 ∉ fullList := by decide

theorem not_mem_1796 : 1796 ∉ fullList := by decide

theorem full_mass : (96 : ℚ) / 2048 = 3 / 64 := by norm_num

theorem halfsum_decomp :
    (96 : ℚ) / 2048 + 1766875 / 67108864 = 4912603 / 67108864 := by norm_num

theorem partial_remainder :
    (4912603 : ℚ) / 67108864 - 96 / 2048 = 1766875 / 67108864 := by norm_num

theorem dens1796_contrib : ((77 : ℚ) / 4096) / 2048 = 77 / 8388608 := by norm_num

theorem dens772_contrib : ((0 : ℚ) / 4096) / 2048 = 0 := by norm_num

theorem assembly (fullMass partialMass : ℚ)
    (hfull : fullMass = 96 / 2048)
    (hpartial : partialMass = 1766875 / 67108864) :
    fullMass + partialMass = 4912603 / 67108864 := by
  rw [hfull, hpartial]; norm_num

theorem assembly_lb (stageDensity fullMass partialMass : ℚ)
    (hfull : fullMass = 96 / 2048)
    (hpartial : partialMass = 1766875 / 67108864)
    (hstage : fullMass + partialMass ≤ stageDensity) :
    (4912603 : ℚ) / 67108864 ≤ stageDensity := by
  have h := assembly fullMass partialMass hfull hpartial
  rw [h] at hstage; exact hstage

theorem full_only_lb (stageDensity : ℚ)
    (hstage : (4912603 : ℚ) / 67108864 ≤ stageDensity) :
    (3 : ℚ) / 64 ≤ stageDensity := by
  have h : (3 : ℚ) / 64 ≤ 4912603 / 67108864 := by norm_num
  exact le_trans h hstage

end TopMergeHeapCap16000Half
