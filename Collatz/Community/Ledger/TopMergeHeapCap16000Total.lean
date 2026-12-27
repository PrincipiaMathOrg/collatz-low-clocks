import Mathlib

namespace TopMergeHeapCap16000Total

def half1List : List Nat :=
  [32, 48, 56, 80, 96, 144, 160, 176, 188, 208, 224, 248,
   252, 288, 304, 312, 336, 352, 400, 416, 432, 480, 544, 560,
   568, 572, 600, 608, 632, 656, 672, 688, 700, 720, 736, 760,
   764, 800, 816, 824, 856, 864, 888, 912, 928, 944, 992, 1056,
   1072, 1080, 1104, 1120, 1144, 1168, 1184, 1200, 1212, 1232, 1248, 1272,
   1312, 1328, 1336, 1340, 1376, 1416, 1420, 1424, 1440, 1456, 1504, 1568,
   1584, 1592, 1596, 1624, 1632, 1680, 1696, 1712, 1724, 1744, 1760, 1784,
   1824, 1840, 1848, 1852, 1888, 1912, 1928, 1936, 1952, 1968, 2008, 2016]

def half2List : List Nat :=
  [2080, 2096, 2104, 2128, 2144, 2192, 2208, 2224, 2236, 2256, 2296, 2300,
   2336, 2352, 2360, 2384, 2392, 2396, 2400, 2448, 2464, 2480, 2528, 2592,
   2608, 2616, 2620, 2648, 2656, 2680, 2704, 2720, 2736, 2748, 2768, 2784,
   2806, 2808, 2848, 2864, 2872, 2904, 2912, 2936, 2960, 2976, 2992, 3040,
   3104, 3120, 3128, 3152, 3168, 3216, 3232, 3248, 3260, 3280, 3296, 3320,
   3360, 3364, 3376, 3384, 3424, 3436, 3464, 3468, 3472, 3488, 3504, 3552,
   3616, 3632, 3640, 3644, 3672, 3680, 3712, 3728, 3744, 3760, 3772, 3792,
   3808, 3832, 3872, 3888, 3896, 3900, 3920, 3936, 3960, 3980, 3984, 4000,
   4016, 4064]

theorem half1_length : half1List.length = 96 := by decide
theorem half2_length : half2List.length = 98 := by decide
theorem half1_nodup : half1List.Nodup := by decide
theorem half2_nodup : half2List.Nodup := by decide
theorem halves_disjoint : ∀ r ∈ half1List, r ∉ half2List := by decide
theorem half1_even_lt : ∀ r ∈ half1List, r % 2 = 0 ∧ r < 2048 := by decide
theorem half2_even_range : ∀ r ∈ half2List, r % 2 = 0 ∧ 2048 ≤ r ∧ r < 4096 := by decide
theorem union_length : (half1List ++ half2List).length = 194 := by
  rw [List.length_append, half1_length, half2_length]
theorem union_nodup : (half1List ++ half2List).Nodup :=
  List.nodup_append.mpr ⟨half1_nodup, half2_nodup, fun a ha b hb hab => halves_disjoint a ha (hab ▸ hb)⟩
theorem union_even_lt : ∀ r ∈ half1List ++ half2List, r % 2 = 0 ∧ r < 4096 := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · have hh := half1_even_lt r h; exact ⟨hh.1, by omega⟩
  · have hh := half2_even_range r h; exact ⟨hh.1, hh.2.2⟩
theorem total_full_mass : (194 : ℚ) / 2048 = 97 / 1024 := by norm_num
theorem combined_total :
    (4912603 : ℚ) / 67108864 + 20177859 / 268435456 = 39828271 / 268435456 := by norm_num
theorem partial_excess :
    (39828271 : ℚ) / 268435456 - 97 / 1024 = 14400303 / 268435456 := by norm_num
theorem assembly_lb (stageDensity half1 half2 : ℚ)
    (h1 : half1 = 4912603 / 67108864)
    (h2 : half2 = 20177859 / 268435456)
    (hstage : half1 + half2 ≤ stageDensity) :
    (39828271 : ℚ) / 268435456 ≤ stageDensity := by
  rw [h1, h2] at hstage
  have h : (4912603 : ℚ) / 67108864 + 20177859 / 268435456 =
      39828271 / 268435456 := by norm_num
  rw [h] at hstage; exact hstage
theorem full_only_lb (stageDensity : ℚ)
    (hstage : (39828271 : ℚ) / 268435456 ≤ stageDensity) :
    (97 : ℚ) / 1024 ≤ stageDensity := by
  have h : (97 : ℚ) / 1024 ≤ 39828271 / 268435456 := by norm_num
  exact le_trans h hstage

end TopMergeHeapCap16000Total
