import Collatz.Community.Ledger.J8CycleWordsBase

/-!
# `J = 8` cycle words: generated case analysis, part 5

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+---+++, -+--+---, -+--+--+, -+--+-+-, -+--+-++, -+--++--, -+--++-+, -+--+++-, -+--++++, -+-+----, -+-+---+, -+-+--+-, -+-+--++ of the labels `(v 0, …, v 7)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J8CycleWords

set_option maxHeartbeats 4000000

theorem sub2055 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2056 := loc2t (s 0 + q)
  have w2057 := Wc (s 0) (s 0 + q) (by ring)
  have w2058 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2059 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k4 p1 p2 p3 p4 p5 p6 p7 p0 g1 g5 g6 g7 w2057 w2058 A2056; rcases A2056 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2056
  rcases hs2059 with hs2059 | hs2059 | hs2059
  ·
    have l2060 := L2 (0) (s 0 + q) (by clear * - hs2059; omega) (by clear * - m2 hs2059; omega)
    have l2061 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2059; omega) (by clear * - hs2059; omega)
    have A2062 := loc2t (s 4 + q)
    have w2063 := Wc (s 4) (s 4 + q) (by ring)
    have w2064 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2065 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j2 j3 j4 j5 j6 j7 p2 p3 p4 p5 p6 p7 g2 g3 g4 g5 g6 g7 w2057 hs2059 l2060 w2063 A2062; rcases A2062 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2062
    have l2066 := L4 (0) (s 4 + q) (by clear * - hs2065; omega) (by clear * - hs2065; omega)
    have l2067 := L4 (0) (s 4 + q - 1) (by clear * - hs2065; omega) (by clear * - hs2065; omega)
    have A2068 := loc2t (s 1 + q)
    have w2069 := Wc (s 1) (s 1 + q) (by ring)
    have w2070 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2071 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - m0 m1 m2 m3 m5 m6 m7 hlast j1 j3 j4 p1 p3 p4 g1 g3 g4 w2057 l2060 hs2065 w2069 w2070 A2068; rcases A2068 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2068
    have l2072 := L2 (0) (s 1 + q) (by clear * - hs2071; omega) (by clear * - hs2071; omega)
    have l2073 := L2 (0) (s 1 + q - 1) (by clear * - hs2071; omega) (by clear * - hs2071; omega)
    have A2074 := loc2t (s 2 + q)
    have w2075 := Wc (s 2) (s 2 + q) (by ring)
    have w2076 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hA m3 m5 m6 m7 hlast j1 j3 j4 p1 p2 p3 p4 g1 g3 g4 w2057 hs2059 l2060 hs2065 hs2071 w2076 A2074; rcases A2074 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2077 := L3 (0) (s 0 + q) (by clear * - hs2059; omega) (by clear * - m3 hs2059; omega)
    have l2078 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2059; omega) (by clear * - hs2059; omega)
    have A2079 := loc2t (s 1 + q)
    have w2080 := Wc (s 1) (s 1 + q) (by ring)
    have w2081 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2082 : s 1 + q = (s 7 + 0 * K) := by clear * - hq1 m0 m1 m2 j0 j2 j4 j5 j6 j7 k4 p1 p2 p4 p5 p6 p7 p0 g2 g5 g6 g7 w2057 w2058 hs2059 l2077 l2078 w2080 w2081 A2079; rcases A2079 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2079
    have l2083 := L7 (0) (s 1 + q) (by clear * - hs2082; omega) (by clear * - hq1 m1 m2 hs2059; omega)
    have l2084 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs2082; omega) (by clear * - hs2082; omega)
    have A2085 := loc2t (s 2 + q)
    have w2086 := Wc (s 2) (s 2 + q) (by ring)
    have w2087 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2088 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 hs2059 hs2082; omega
    clear A2085
    have l2089 := L7 (0) (s 2 + q) (by clear * - hs2088; omega) (by clear * - hs2088; omega)
    have l2090 := L7 (0) (s 2 + q - 1) (by clear * - hs2088; omega) (by clear * - hs2088; omega)
    have A2091 := loc2t (s 3 + q)
    have w2092 := Wc (s 3) (s 3 + q) (by ring)
    have w2093 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 m6 j0 j4 j5 j6 j7 k4 p4 p5 p6 p7 p0 g5 g6 g7 w2057 hs2059 l2077 hs2082 hs2088 w2092 A2091; rcases A2091 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2094 := L4 (0) (s 0 + q) (by clear * - hs2059; omega) (by clear * - m4 hs2059; omega)
    have l2095 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs2059; omega) (by clear * - hs2059; omega)
    have A2096 := loc2t (s 1 + q)
    have w2097 := Wc (s 1) (s 1 + q) (by ring)
    have w2098 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j3 j4 j5 j6 j7 k4 p2 p3 p4 p5 p6 p7 p0 g2 g3 g5 g6 g7 w2058 hs2059 l2095 w2097 A2096; rcases A2096 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2099 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2100 := loc2t (s 1 + q)
  have w2101 := Wc (s 1) (s 1 + q) (by ring)
  have w2102 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2103 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j5 j6 j7 p1 p2 p3 p5 p6 p7 p0 g0 g1 g2 g3 g5 g6 g7 w2101 w2102 A2100; rcases A2100 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2100
  rcases hs2103 with hs2103 | hs2103 | hs2103
  ·
    have l2104 := L2 (0) (s 1 + q) (by clear * - hs2103; omega) (by clear * - hs2103; omega)
    have l2105 := L2 (0) (s 1 + q - 1) (by clear * - hs2103; omega) (by clear * - hs2103; omega)
    have A2106 := loc2t (s 4 + q)
    have w2107 := Wc (s 4) (s 4 + q) (by ring)
    have w2108 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m3 m4 m5 m6 m7 hlast j0 j3 j5 j6 j7 p1 p3 p4 p5 p6 p7 p0 g0 g3 g5 g6 g7 w2101 w2102 hs2103 l2104 l2105 w2107 w2108 A2106; rcases A2106 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2109 := L4 (0) (s 1 + q) (by clear * - hs2103; omega) (by clear * - m4 hs2103; omega)
    have l2110 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2103; omega) (by clear * - hs2103; omega)
    have A2111 := loc2t (s 0 + q)
    have w2112 := Wc (s 0) (s 0 + q) (by ring)
    have w2113 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2114 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j2 j3 j5 j6 j7 k2 k3 p1 p2 p3 p5 p6 p7 p0 g5 g6 g7 w2101 w2102 l2109 l2110 w2112 w2113 A2111; rcases A2111 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2111
    have l2115 := L3 (0) (s 0 + q) (by clear * - hs2114; omega) (by clear * - m0 hs2103; omega)
    have l2116 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2114; omega) (by clear * - hs2114; omega)
    have A2117 := loc2t (s 2 + q)
    have w2118 := Wc (s 2) (s 2 + q) (by ring)
    have w2119 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2120 : s 2 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j5 j6 j7 p2 p5 p6 p7 p0 g5 g6 g7 w2101 l2109 w2113 hs2114 l2116 w2118 w2119 A2117; rcases A2117 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2117
    have l2121 := L6 (0) (s 2 + q) (by clear * - hs2120; omega) (by clear * - m6 hs2120; omega)
    have l2122 := L5 (0) (s 2 + q - 1) (by clear * - m5 hs2120; omega) (by clear * - hs2120; omega)
    have A2123 := loc2t (s 3 + q)
    have w2124 := Wc (s 3) (s 3 + q) (by ring)
    have w2125 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j2 j5 j6 j7 k2 p1 p2 p5 p6 p7 p0 g5 g6 g7 w2101 w2102 hs2103 l2109 l2110 w2113 hs2114 l2116 w2124 A2123; rcases A2123 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2126 := L7 (0) (s 1 + q) (by clear * - hs2103; omega) (by clear * - hs2103; omega)
    have l2127 := L7 (0) (s 1 + q - 1) (by clear * - hs2103; omega) (by clear * - hs2103; omega)
    have A2128 := loc2t (s 4 + q)
    have w2129 := Wc (s 4) (s 4 + q) (by ring)
    have w2130 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j5 j6 j7 p1 p5 p6 p7 g1 g5 g6 g7 w2101 hs2103 l2126 w2129 A2128; rcases A2128 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2180 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (hs2135 : s 4 + q = (s 7 + 0 * K))
    (hs2177 : s 7 - q = (s 4 + 0 * K))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w2133 := Wc (s 4) (s 4 + q) (by ring)
  have w2134 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l2171 := L7 (0) (s 4 + q) (by clear * - hs2135; omega) (by clear * - m7 hlast hs2135; omega)
  have l2172 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2135; omega) (by clear * - hs2135; omega)
  have w2175 := Wc (s 7 - q) (s 7) (by ring)
  have w2176 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have l2178 := L4 (0) (s 7 - q) (by clear * - hs2135; omega) (by clear * - m4 hs2135; omega)
  have l2179 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs2135; omega) (by clear * - hs2135; omega)
  have A2181 := loc2t (s 1 + q)
  have w2182 := Wc (s 1) (s 1 + q) (by ring)
  have w2183 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2184 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j1 j2 j3 j5 p2 p3 p4 p5 g1 g2 g3 g5 w2134 hs2135 l2172 w2182 w2183 A2181; rcases A2181 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2181
  rcases hs2184 with hs2184 | hs2184 | hs2184 | hs2184
  ·
    have l2185 := L2 (0) (s 1 + q) (by clear * - hs2184; omega) (by clear * - hs2184; omega)
    have l2186 := L2 (0) (s 1 + q - 1) (by clear * - hs2184; omega) (by clear * - hs2184; omega)
    have A2187 := loc2t (s 7 + q)
    have w2188 := Wc (s 7) (s 7 + q) (by ring)
    have w2189 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2190 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 hlast j1 j3 p3 p4 p7 g1 g3 w2134 hs2135 l2172 w2183 hs2184 l2186 w2189 A2187; rcases A2187 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2187
    have l2191 := L2 (1) (s 7 + q) (by clear * - hs2190; omega) (by clear * - hs2190; omega)
    have l2192 := L2 (1) (s 7 + q - 1) (by clear * - hs2190; omega) (by clear * - hs2190; omega)
    have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2183 l2186 w2188 l2191; omega
    have e1 : v 1 = 1 := by clear * - j1 g1 w2182 w2183 l2185 l2186; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2183 l2186 w2188 l2191; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2183 l2186 w2188 l2191; omega
    have e4 : v 4 = 2 := by clear * - j0 j3 j4 j5 j6 k3 p1 p3 p4 p5 p6 p7 p0 g3 g5 g6 w2133 l2171 w2183 l2186 w2188 w2189 l2191 l2192; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2183 l2186 w2188 l2191; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w2183 l2186 w2188 l2191; omega
    have e7 : v 7 = 1 := by clear * - j7 g7 w2188 w2189 l2191 l2192; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T4
  ·
    have l2193 := L4 (0) (s 1 + q) (by clear * - hs2184; omega) (by clear * - m4 hs2184; omega)
    have l2194 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2184; omega) (by clear * - hs2184; omega)
    have A2195 := loc2u (s 4 - q)
    have w2196 := Wc (s 4 - q) (s 4) (by ring)
    have w2197 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2198 : s 4 - q = (s 1 + 0 * K) := by clear * - hs2184; omega
    clear A2195
    have l2199 := L1 (0) (s 4 - q) (by clear * - hs2184; omega) (by clear * - m1 hs2184; omega)
    have l2200 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2184; omega) (by clear * - hs2184; omega)
    have A2201 := loc2t (s 7 + q)
    have w2202 := Wc (s 7) (s 7 + q) (by ring)
    have w2203 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2204 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by clear * - hA m0 m4 m7 hlast j2 j3 j5 j6 p2 p3 p4 p5 p6 p7 g2 g3 g5 g6 w2133 w2134 hs2135 l2171 l2172 hs2184 w2202 w2203 A2201; rcases A2201 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2201
    rcases hs2204 with hs2204 | hs2204
    ·
      have l2205 := L2 (1) (s 7 + q) (by clear * - hs2204; omega) (by clear * - hs2204; omega)
      have l2206 := L2 (1) (s 7 + q - 1) (by clear * - hs2204; omega) (by clear * - hs2204; omega)
      have A2207 := loc2t (s 0 + q)
      have w2208 := Wc (s 0) (s 0 + q) (by ring)
      have w2209 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2210 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m0 m1 m4 m5 m7 hlast j3 j5 j6 p3 p5 p6 p7 p0 g3 g5 g6 w2133 l2171 hs2184 w2203 hs2204 l2206 w2209 A2207; rcases A2207 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2207
      rcases hs2210 with hs2210 | hs2210
      ·
        have l2211 := L2 (0) (s 0 + q) (by clear * - hs2210; omega) (by clear * - hs2210; omega)
        have l2212 := L2 (0) (s 0 + q - 1) (by clear * - hs2210; omega) (by clear * - hs2210; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2202 l2205 w2208 l2211; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 p0 g1 w2202 l2205 w2208 l2211; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2202 l2205 w2208 l2211; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2202 l2205 w2208 l2211; omega
        have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p1 p3 p4 p5 p6 p7 g3 g5 g6 w2133 l2171 w2183 l2194 w2202 w2203 l2205 l2206 w2208 l2211; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2202 l2205 w2208 l2211; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w2202 l2205 w2208 l2211; omega
        have e7 : v 7 = 1 := by clear * - j7 g7 w2202 w2203 l2205 l2206; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T4
      ·
        have l2213 := L3 (0) (s 0 + q) (by clear * - hs2210; omega) (by clear * - m0 hs2184; omega)
        have l2214 := L2 (0) (s 0 + q - 1) (by clear * - m7 hlast hs2204; omega) (by clear * - hs2210; omega)
        have A2215 := loc2u (s 0 - q)
        have w2216 := Wc (s 0 - q) (s 0) (by ring)
        have w2217 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
        have hs2218 : s 0 - q = (s 5 - 1 * K) ∨ ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) := by clear * - m1 m3 m4 j0 j1 j2 j5 j6 k2 p1 p2 p5 p6 p7 p0 g1 g5 g6 w2133 hs2135 l2171 hs2184 w2203 hs2204 l2206 hs2210 w2216 w2217 A2215; rcases A2215 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A2215
        rcases hs2218 with hs2218 | hs2218 | hs2218
        ·
          have l2219 := L5 (-1) (s 0 - q) (by clear * - hs2218; omega) (by clear * - m5 hs2218; omega)
          have l2220 := L4 (-1) (s 0 - q - 1) (by clear * - m7 hlast hs2135; omega) (by clear * - hs2218; omega)
          have e0 : v 0 = -1 := by clear * - j0 j6 p6 p7 p0 g0 g6 w2202 w2203 l2205 l2206 w2216 l2219; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j6 k2 p1 p2 p6 p7 p0 g1 g6 w2202 w2203 l2205 l2206 w2216 l2219; omega
          have e2 : v 2 = -1 := by clear * - j0 j6 k2 p6 p7 p0 g2 g6 w2202 w2203 l2205 l2206 w2216 l2219; omega
          have e3 : v 3 = -1 := by clear * - j3 p3 p4 p7 g3 w2134 l2172 w2203 l2206; omega
          have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2133 w2134 l2171 l2172 w2202 w2203 l2205 l2206; omega
          have e5 : v 5 = -1 := by clear * - j5 j6 p5 p6 p7 g5 g6 w2133 l2171 w2202 w2203 l2205 l2206; omega
          have e6 : v 6 = -1 := by clear * - j0 j6 k6 p6 p7 p0 g6 w2202 w2203 l2205 l2206 w2216 l2219; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w2202 w2203 l2205 l2206; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T4
        ·
          have l2221 := L5 (-1) (s 0 - q) (by clear * - hs2218; omega) (by clear * - hs2218; omega)
          have l2222 := L5 (-1) (s 0 - q - 1) (by clear * - hs2218; omega) (by clear * - hs2218; omega)
          have e0 : v 0 = -1 := by clear * - j0 g0 w2216 w2217 l2221 l2222; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j6 k2 p1 p2 p6 p7 g1 g6 w2203 l2206 w2216 w2217 l2221 l2222; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2216 w2217 l2221 l2222; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2216 w2217 l2221 l2222; omega
          have e4 : v 4 = 2 := by clear * - j3 j4 j5 j6 p3 p4 p5 p6 p7 g3 g5 g6 w2133 w2134 l2171 l2172 w2202 w2203 l2205 l2206; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2216 w2217 l2221 l2222; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2216 w2217 l2221 l2222; omega
          have e7 : v 7 = 1 := by clear * - j3 j7 p1 p3 p0 g3 g7 w2183 l2194 w2203 l2206 w2216 w2217 l2221 l2222; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T4
        ·
          have l2223 := L6 (-1) (s 0 - q) (by clear * - hs2218; omega) (by clear * - m0 m1 hs2204; omega)
          have l2224 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2218; omega) (by clear * - hs2218; omega)
          have A2225 := loc2t (s 3 + q)
          have w2226 := Wc (s 3) (s 3 + q) (by ring)
          have w2227 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
          have hs2228 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - m0 m1 hs2135 hs2184 hs2204 hs2210 hs2218; omega
          clear A2225
          have l2229 := L6 (0) (s 3 + q) (by clear * - hs2228; omega) (by clear * - hs2228; omega)
          have l2230 := L6 (0) (s 3 + q - 1) (by clear * - hs2228; omega) (by clear * - hs2228; omega)
          have A2231 := loc2t (s 5 + q)
          have w2232 := Wc (s 5) (s 5 + q) (by ring)
          have w2233 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
          have hs2234 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - m4 m5 hs2135 hs2218; omega
          clear A2231
          have l2235 := L7 (0) (s 5 + q) (by clear * - hs2234; omega) (by clear * - hs2234; omega)
          have l2236 := L7 (0) (s 5 + q - 1) (by clear * - hs2234; omega) (by clear * - hs2234; omega)
          have A2237 := loc2t (s 6 + q)
          have w2238 := Wc (s 6) (s 6 + q) (by ring)
          have w2239 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
          have hs2240 : s 6 + q = (s 0 + 1 * K) := by clear * - hs2218; omega
          clear A2237
          have l2241 := L0 (1) (s 6 + q) (by clear * - hs2218; omega) (by clear * - m0 hs2240; omega)
          have l2242 := L7 (0) (s 6 + q - 1) (by clear * - m7 hlast hs2240; omega) (by clear * - hs2218; omega)
          have A2243 := loc2u (s 1 - q)
          have w2244 := Wc (s 1 - q) (s 1) (by ring)
          have w2245 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          exfalso; (clear * - m0 m1 m3 m4 j2 j3 p2 p3 p4 g2 g3 w2134 l2172 hs2204 hs2234 hs2240 w2244 A2243; rcases A2243 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l2246 := L3 (1) (s 7 + q) (by clear * - hs2204; omega) (by clear * - hs2204; omega)
      have l2247 := L3 (1) (s 7 + q - 1) (by clear * - hs2204; omega) (by clear * - hs2204; omega)
      have A2248 := loc2t (s 0 + q)
      have w2249 := Wc (s 0) (s 0 + q) (by ring)
      have w2250 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2251 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - m0 m7 hlast hs2184 hs2204; omega
      clear A2248
      have l2252 := L3 (0) (s 0 + q) (by clear * - hs2251; omega) (by clear * - hs2251; omega)
      have l2253 := L3 (0) (s 0 + q - 1) (by clear * - hs2251; omega) (by clear * - hs2251; omega)
      have A2254 := loc2u (s 1 - q)
      have w2255 := Wc (s 1 - q) (s 1) (by ring)
      have w2256 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      exfalso; (clear * - hq1 m0 m1 m2 m7 hlast j0 j2 j3 j5 j6 p1 p2 p3 p5 p6 p0 g0 g2 g3 g5 g6 hs2184 w2202 hs2204 l2246 w2255 w2256 A2254; rcases A2254 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2257 := L4 (0) (s 1 + q) (by clear * - hs2184; omega) (by clear * - hs2184; omega)
    have l2258 := L4 (0) (s 1 + q - 1) (by clear * - hs2184; omega) (by clear * - hs2184; omega)
    have A2259 := loc2t (s 7 + q)
    have w2260 := Wc (s 7) (s 7 + q) (by ring)
    have w2261 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m5 m6 m7 hlast j0 j1 j2 j5 j6 k2 p1 p2 p5 p6 p7 p0 g0 g1 g5 g6 w2133 hs2135 l2171 w2183 hs2184 l2258 w2260 w2261 A2259; rcases A2259 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2262 := L5 (0) (s 1 + q) (by clear * - hs2184; omega) (by clear * - hs2184; omega)
    have l2263 := L5 (0) (s 1 + q - 1) (by clear * - hs2184; omega) (by clear * - hs2184; omega)
    have A2264 := loc2t (s 5 + q)
    have w2265 := Wc (s 5) (s 5 + q) (by ring)
    have w2266 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2267 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) ∨ s 5 + q = (s 0 + 1 * K) := by clear * - hq1 m1 m2 m3 m4 m6 m7 hlast j1 j5 p1 g1 g5 hs2135 w2182 hs2184 l2262 w2266 A2264; rcases A2264 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2264
    rcases hs2267 with hs2267 | hs2267
    ·
      have l2268 := L7 (0) (s 5 + q) (by clear * - hs2267; omega) (by clear * - hs2267; omega)
      have l2269 := L7 (0) (s 5 + q - 1) (by clear * - hs2267; omega) (by clear * - hs2267; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2183 l2263 w2265 l2268; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2182 w2183 l2262 l2263; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2183 l2263 w2265 l2268; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2183 l2263 w2265 l2268; omega
      have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 p0 g1 g2 g3 g5 w2133 l2171 w2182 w2183 l2262 l2263 w2265 l2268; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2183 l2263 w2265 l2268; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w2183 l2263 w2265 l2268; omega
      have e7 : v 7 = 1 := by clear * - j0 j6 j7 k6 p1 p6 p7 p0 g7 w2183 l2263 w2265 l2268; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T4
    ·
      have l2270 := L0 (1) (s 5 + q) (by clear * - hs2267; omega) (by clear * - hq1 hs2184; omega)
      have l2271 := L7 (0) (s 5 + q - 1) (by clear * - m7 hlast hs2267; omega) (by clear * - hs2267; omega)
      have A2272 := loc2t (s 0 + q)
      have w2273 := Wc (s 0) (s 0 + q) (by ring)
      have w2274 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2275 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m1 m2 m3 m4 m6 j0 j1 j2 j3 j5 p1 p2 p3 p5 g0 g1 g2 g3 g5 w2182 w2183 hs2184 l2262 l2263 hs2267 w2273 w2274 A2272; rcases A2272 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2272
      rcases hs2275 with hs2275 | hs2275 | hs2275 | hs2275
      ·
        have l2276 := L0 (0) (s 0 + q) (by clear * - hs2275; omega) (by clear * - hs2275; omega)
        have l2277 := L0 (0) (s 0 + q - 1) (by clear * - hs2275; omega) (by clear * - hs2275; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w2274 l2277; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w2182 w2183 l2262 l2263; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2274 l2277; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2274 l2277; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j2 j3 j4 j5 k2 k3 p1 p2 p3 p4 p5 p0 g1 g2 g3 g5 w2133 l2171 w2182 l2262 w2274 l2277; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2274 l2277; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2274 l2277; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j6 j7 k6 p1 p6 p7 p0 g1 g7 w2182 l2262 w2274 l2277; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T4
      ·
        have l2278 := L2 (0) (s 0 + q) (by clear * - hs2275; omega) (by clear * - m2 hs2275; omega)
        have l2279 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2275; omega) (by clear * - hs2275; omega)
        have A2280 := loc2t (s 6 + q)
        have w2281 := Wc (s 6) (s 6 + q) (by ring)
        have w2282 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs2283 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m2 m3 m4 m5 m6 m7 hlast j1 j3 p1 p3 p4 g1 g3 w2134 l2172 hs2267 w2273 hs2275 l2278 w2281 A2280; rcases A2280 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A2280
        have l2284 := L0 (1) (s 6 + q) (by clear * - hs2283; omega) (by clear * - hs2283; omega)
        have l2285 := L0 (1) (s 6 + q - 1) (by clear * - hs2283; omega) (by clear * - hs2283; omega)
        have A2286 := loc2t (s 7 + q)
        have w2287 := Wc (s 7) (s 7 + q) (by ring)
        have w2288 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
        have hs2289 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) ∨ s 7 + q = (s 1 + 1 * K) := by clear * - m2 m3 m4 m6 j1 j3 p1 p3 p4 p7 g1 g3 w2134 hs2135 l2172 hs2184 hs2267 w2273 hs2275 l2278 w2288 A2286; rcases A2286 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A2286
        rcases hs2289 with hs2289 | hs2289
        ·
          have l2290 := L0 (1) (s 7 + q) (by clear * - hs2289; omega) (by clear * - hs2289; omega)
          have l2291 := L0 (1) (s 7 + q - 1) (by clear * - hs2289; omega) (by clear * - hs2289; omega)
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w2287 l2290; omega
          have e1 : v 1 = 1 := by clear * - j1 g1 w2182 w2183 l2262 l2263; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w2287 l2290; omega
          have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w2287 l2290; omega
          have e4 : v 4 = 2 := by clear * - j1 j3 j4 j5 p1 p3 p4 p5 g1 g3 g5 w2133 w2134 l2171 l2172 w2182 l2262 w2273 l2278 w2281 l2284 w2287 l2290; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w2287 l2290; omega
          have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w2287 l2290; omega
          have e7 : v 7 = 1 := by clear * - j7 p7 g7 w2281 l2284 w2287 l2290; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T4
        ·
          have l2292 := L1 (1) (s 7 + q) (by clear * - hs2289; omega) (by clear * - m7 hlast hs2275; omega)
          have l2293 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs2283; omega) (by clear * - hs2289; omega)
          have A2294 := loc2u (s 0 - q)
          have w2295 := Wc (s 0 - q) (s 0) (by ring)
          have w2296 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
          have hs2297 : s 0 - q = (s 5 - 1 * K) := by clear * - hs2267; omega
          clear A2294
          have l2298 := L5 (-1) (s 0 - q) (by clear * - hs2267; omega) (by clear * - hs2283; omega)
          have l2299 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs2267; omega) (by clear * - hs2267; omega)
          have A2300 := loc2u (s 1 - q)
          have w2301 := Wc (s 1 - q) (s 1) (by ring)
          have w2302 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
          have hs2303 : s 1 - q = (s 7 - 1 * K) := by clear * - hs2289; omega
          clear A2300
          have l2304 := L7 (-1) (s 1 - q) (by clear * - hs2303; omega) (by clear * - m7 hlast hs2289; omega)
          have l2305 := L6 (-1) (s 1 - q - 1) (by clear * - hs2283; omega) (by clear * - hs2289; omega)
          have A2306 := loc2u (s 2 - q)
          have w2307 := Wc (s 2 - q) (s 2) (by ring)
          have w2308 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
          have hs2309 : s 2 - q = (s 0 + 0 * K) := by clear * - hs2275; omega
          clear A2306
          have l2310 := L0 (0) (s 2 - q) (by clear * - hs2275; omega) (by clear * - m2 m3 m4 hs2184; omega)
          have l2311 := L7 (-1) (s 2 - q - 1) (by clear * - m1 hs2289; omega) (by clear * - hs2275; omega)
          have A2312 := loc2u (s 3 - q)
          have w2313 := Wc (s 3 - q) (s 3) (by ring)
          have w2314 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
          have hs2315 : ((s 0 + 0 * K) < s 3 - q ∧ s 3 - q < (s 1 + 0 * K)) := by clear * - m2 m3 m4 hs2184 hs2275; omega
          clear A2312
          have l2316 := L0 (0) (s 3 - q) (by clear * - hs2315; omega) (by clear * - hs2315; omega)
          have l2317 := L0 (0) (s 3 - q - 1) (by clear * - hs2315; omega) (by clear * - hs2315; omega)
          have A2318 := loc2u (s 4 - q)
          have w2319 := Wc (s 4 - q) (s 4) (by ring)
          have w2320 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
          exfalso; (clear * - m1 m2 m3 m4 j3 j5 j6 p3 p4 p5 p6 g3 g5 g6 hs2184 hs2267 w2273 l2278 w2281 l2284 hs2303 hs2315 w2319 w2320 A2318; rcases A2318 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l2321 := L2 (0) (s 0 + q) (by clear * - hs2275; omega) (by clear * - hs2275; omega)
        have l2322 := L2 (0) (s 0 + q - 1) (by clear * - hs2275; omega) (by clear * - hs2275; omega)
        have e0 : v 0 = -1 := by clear * - j0 g0 w2273 w2274 l2321 l2322; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w2182 w2183 l2262 l2263; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 g2 w2273 w2274 l2321 l2322; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 g3 w2273 w2274 l2321 l2322; omega
        have e4 : v 4 = 2 := by clear * - j0 j1 j3 j4 j5 k3 k5 p1 p3 p4 p5 g1 g3 g5 w2182 w2183 l2262 l2263 w2273 w2274 l2321 l2322; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 g5 w2273 w2274 l2321 l2322; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 g6 w2273 w2274 l2321 l2322; omega
        have e7 : v 7 = 1 := by clear * - j0 j1 j6 j7 k6 p1 p6 p7 p0 g1 g7 w2182 l2262 w2273 w2274 l2321 l2322; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T4
      ·
        have l2323 := L3 (0) (s 0 + q) (by clear * - hs2275; omega) (by clear * - m3 hs2275; omega)
        have l2324 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2275; omega) (by clear * - hs2275; omega)
        have e0 : v 0 = -1 := by clear * - j0 j2 p1 p2 g0 g2 w2182 w2183 l2262 l2263 w2274 l2324; omega
        have e1 : v 1 = 1 := by clear * - j1 g1 w2182 w2183 l2262 l2263; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 k2 p1 p2 g2 w2182 w2183 l2262 l2263 w2274 l2324; omega
        have e3 : v 3 = -1 := by clear * - j0 j2 k3 p1 p2 g2 g3 w2182 w2183 l2262 l2263 w2274 l2324; omega
        have e4 : v 4 = 2 := by clear * - j0 j2 j3 j4 j5 k3 k5 p1 p2 p3 p4 p5 g2 g3 g5 w2182 w2183 l2262 l2263 w2274 l2324; omega
        have e5 : v 5 = -1 := by clear * - j0 j2 k5 p1 p2 g2 g5 w2182 w2183 l2262 l2263 w2274 l2324; omega
        have e6 : v 6 = -1 := by clear * - j0 j2 k6 p1 p2 g2 g6 w2182 w2183 l2262 l2263 w2274 l2324; omega
        have e7 : v 7 = 1 := by clear * - j0 j2 j6 j7 k6 p1 p2 p6 p7 p0 g2 g7 w2182 w2183 l2262 l2263 w2274 l2324; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T4

theorem sub2173 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (hs2135 : s 4 + q = (s 7 + 0 * K))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w2133 := Wc (s 4) (s 4 + q) (by ring)
  have w2134 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have l2171 := L7 (0) (s 4 + q) (by clear * - hs2135; omega) (by clear * - m7 hlast hs2135; omega)
  have l2172 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2135; omega) (by clear * - hs2135; omega)
  have A2174 := loc2u (s 7 - q)
  have w2175 := Wc (s 7 - q) (s 7) (by ring)
  have w2176 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
  have hs2177 : s 7 - q = (s 4 + 0 * K) := by clear * - hs2135; omega
  clear A2174
  have l2178 := L4 (0) (s 7 - q) (by clear * - hs2135; omega) (by clear * - m4 hs2135; omega)
  have l2179 := L3 (0) (s 7 - q - 1) (by clear * - m3 hs2135; omega) (by clear * - hs2135; omega)
  exact sub2180 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs2135 hs2177

theorem sub2131 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2132 := loc2t (s 4 + q)
  have w2133 := Wc (s 4) (s 4 + q) (by ring)
  have w2134 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
  have hs2135 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) ∨ s 4 + q = (s 1 + 1 * K) ∨ ((s 2 + 1 * K) < s 4 + q ∧ s 4 + q < (s 3 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j3 j4 j5 j6 p2 p3 p4 p5 p6 p0 g0 g2 g3 g4 g5 g6 w2133 w2134 A2132; rcases A2132 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2132
  rcases hs2135 with hs2135 | hs2135 | hs2135 | hs2135 | hs2135 | hs2135
  ·
    have l2136 := L5 (0) (s 4 + q) (by clear * - hs2135; omega) (by clear * - hs2135; omega)
    have l2137 := L5 (0) (s 4 + q - 1) (by clear * - hs2135; omega) (by clear * - hs2135; omega)
    have A2138 := loc2u (s 7 - q)
    have w2139 := Wc (s 7 - q) (s 7) (by ring)
    have w2140 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs2141 : ((s 5 + 0 * K) < s 7 - q ∧ s 7 - q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m6 m7 hlast j4 j6 j7 p6 p7 g4 g6 g7 w2134 hs2135 l2137 w2139 w2140 A2138; rcases A2138 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2138
    have l2142 := L5 (0) (s 7 - q) (by clear * - hs2141; omega) (by clear * - hs2141; omega)
    have l2143 := L5 (0) (s 7 - q - 1) (by clear * - hs2141; omega) (by clear * - hs2141; omega)
    have A2144 := loc2t (s 1 + q)
    have w2145 := Wc (s 1) (s 1 + q) (by ring)
    have w2146 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2147 : s 1 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m2 m3 m6 m7 hlast j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2134 hs2135 l2137 w2139 l2142 w2145 w2146 A2144; rcases A2144 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2144
    have l2148 := L4 (0) (s 1 + q) (by clear * - hs2147; omega) (by clear * - m4 hs2147; omega)
    have l2149 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2147; omega) (by clear * - hs2147; omega)
    have A2150 := loc2t (s 7 + q)
    have w2151 := Wc (s 7) (s 7 + q) (by ring)
    have w2152 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2153 : ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by clear * - hA m0 m4 m7 hlast j2 j3 j6 p2 p3 p4 p6 p7 g2 g3 g6 w2134 l2137 hs2141 hs2147 w2152 A2150; rcases A2150 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2150
    have l2154 := L3 (1) (s 7 + q) (by clear * - hs2153; omega) (by clear * - hs2153; omega)
    have l2155 := L3 (1) (s 7 + q - 1) (by clear * - hs2153; omega) (by clear * - hs2153; omega)
    have A2156 := loc2t (s 0 + q)
    have w2157 := Wc (s 0) (s 0 + q) (by ring)
    have w2158 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2159 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - m0 m7 hlast hs2147 hs2153; omega
    clear A2156
    have l2160 := L3 (0) (s 0 + q) (by clear * - hs2159; omega) (by clear * - hs2159; omega)
    have l2161 := L3 (0) (s 0 + q - 1) (by clear * - hs2159; omega) (by clear * - hs2159; omega)
    have A2162 := loc2u (s 0 - q)
    have w2163 := Wc (s 0 - q) (s 0) (by ring)
    have w2164 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2165 : ((s 5 - 1 * K) < s 0 - q ∧ s 0 - q < (s 6 - 1 * K)) := by clear * - hA m6 m7 hlast hs2135 hs2141 hs2159; omega
    clear A2162
    have l2166 := L5 (-1) (s 0 - q) (by clear * - hs2165; omega) (by clear * - hs2165; omega)
    have l2167 := L5 (-1) (s 0 - q - 1) (by clear * - hs2165; omega) (by clear * - hs2165; omega)
    have A2168 := loc2u (s 1 - q)
    have w2169 := Wc (s 1 - q) (s 1) (by ring)
    have w2170 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (clear * - hA m0 m6 m7 hlast j0 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2134 hs2135 l2137 w2139 l2142 hs2147 w2169 w2170 A2168; rcases A2168 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2171 := L7 (0) (s 4 + q) (by clear * - hs2135; omega) (by clear * - m7 hlast hs2135; omega)
    have l2172 := L6 (0) (s 4 + q - 1) (by clear * - m6 hs2135; omega) (by clear * - hs2135; omega)
    exact sub2173 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs2135
  ·
    have l2325 := L7 (0) (s 4 + q) (by clear * - hs2135; omega) (by clear * - hs2135; omega)
    have l2326 := L7 (0) (s 4 + q - 1) (by clear * - hs2135; omega) (by clear * - hs2135; omega)
    have A2327 := loc2t (s 1 + q)
    have w2328 := Wc (s 1) (s 1 + q) (by ring)
    have w2329 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2330 : s 1 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 j0 j2 j3 j5 j7 p1 p2 p3 p4 p5 p7 p0 g0 g2 g3 g5 g7 w2134 hs2135 l2326 w2328 w2329 A2327; rcases A2327 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2327
    have l2331 := L4 (0) (s 1 + q) (by clear * - hs2330; omega) (by clear * - m4 hs2330; omega)
    have l2332 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2330; omega) (by clear * - hs2330; omega)
    have A2333 := loc2u (s 1 - q)
    have w2334 := Wc (s 1 - q) (s 1) (by ring)
    have w2335 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (clear * - hq2 m0 j0 j2 j3 j5 j7 p1 p2 p3 p4 p5 p7 p0 g0 g2 g3 g5 g7 w2134 hs2135 l2326 hs2330 w2334 w2335 A2333; rcases A2333 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2336 := L0 (1) (s 4 + q) (by clear * - hs2135; omega) (by clear * - hs2135; omega)
    have l2337 := L0 (1) (s 4 + q - 1) (by clear * - hs2135; omega) (by clear * - hs2135; omega)
    have A2338 := loc2t (s 7 + q)
    have w2339 := Wc (s 7) (s 7 + q) (by ring)
    have w2340 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hq1 m4 m5 m6 m7 hlast j0 j1 j3 j5 j6 p1 p3 p5 p6 p7 p0 g0 g1 g3 g5 g6 w2133 hs2135 l2336 w2339 w2340 A2338; rcases A2338 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2341 := L1 (1) (s 4 + q) (by clear * - hs2135; omega) (by clear * - m1 hs2135; omega)
    have l2342 := L0 (1) (s 4 + q - 1) (by clear * - m0 hs2135; omega) (by clear * - hs2135; omega)
    have A2343 := loc2t (s 1 + q)
    have w2344 := Wc (s 1) (s 1 + q) (by ring)
    have w2345 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2346 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hq1 m0 m4 m5 m6 m7 hlast j1 j2 j3 p2 p3 g1 g2 g3 hs2135 w2344 w2345 A2343; rcases A2343 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2343
    have l2347 := L2 (0) (s 1 + q) (by clear * - hs2346; omega) (by clear * - hs2346; omega)
    have l2348 := L2 (0) (s 1 + q - 1) (by clear * - hs2346; omega) (by clear * - hs2346; omega)
    have A2349 := loc2t (s 7 + q)
    have w2350 := Wc (s 7) (s 7 + q) (by ring)
    have w2351 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2352 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by clear * - m0 m3 m4 m5 m6 m7 hlast j5 j6 p5 p6 p7 g5 g6 w2133 hs2135 l2341 hs2346 w2351 A2349; rcases A2349 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2349
    have l2353 := L2 (1) (s 7 + q) (by clear * - hs2352; omega) (by clear * - hs2352; omega)
    have l2354 := L2 (1) (s 7 + q - 1) (by clear * - hs2352; omega) (by clear * - hs2352; omega)
    have e0 : v 0 = -1 := by clear * - j0 p1 p0 g0 w2345 l2348 w2350 l2353; omega
    have e1 : v 1 = 1 := by clear * - j1 g1 w2344 w2345 l2347 l2348; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p1 p0 g2 w2345 l2348 w2350 l2353; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p1 p0 g3 w2345 l2348 w2350 l2353; omega
    have e4 : v 4 = 2 := by clear * - j0 j3 j4 j5 j6 k3 p1 p3 p4 p5 p6 p7 p0 g3 g5 g6 w2133 l2341 w2344 w2345 l2347 l2348 w2350 w2351 l2353 l2354; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p1 p0 g5 w2345 l2348 w2350 l2353; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p1 p0 g6 w2345 l2348 w2350 l2353; omega
    have e7 : v 7 = 1 := by clear * - j7 g7 w2350 w2351 l2353 l2354; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T4
  ·
    have l2355 := L2 (1) (s 4 + q) (by clear * - hs2135; omega) (by clear * - hs2135; omega)
    have l2356 := L2 (1) (s 4 + q - 1) (by clear * - hs2135; omega) (by clear * - hs2135; omega)
    have A2357 := loc2t (s 1 + q)
    have w2358 := Wc (s 1) (s 1 + q) (by ring)
    have w2359 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2360 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hq1 m0 m1 m4 m5 m6 m7 hlast j2 j3 p2 p3 g2 g3 hs2135 w2358 A2357; rcases A2357 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2357
    have l2361 := L2 (0) (s 1 + q) (by clear * - hs2360; omega) (by clear * - hs2360; omega)
    have l2362 := L2 (0) (s 1 + q - 1) (by clear * - hs2360; omega) (by clear * - hs2360; omega)
    have A2363 := loc2t (s 0 + q)
    have w2364 := Wc (s 0) (s 0 + q) (by ring)
    have w2365 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2366 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - m0 m4 m5 m6 m7 hlast hs2135 hs2360; omega
    clear A2363
    have l2367 := L2 (0) (s 0 + q) (by clear * - hs2366; omega) (by clear * - hs2366; omega)
    have l2368 := L2 (0) (s 0 + q - 1) (by clear * - hs2366; omega) (by clear * - hs2366; omega)
    have A2369 := loc2t (s 5 + q)
    have w2370 := Wc (s 5) (s 5 + q) (by ring)
    have w2371 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2372 : ((s 2 + 1 * K) < s 5 + q ∧ s 5 + q < (s 3 + 1 * K)) := by clear * - m0 m4 m5 m6 m7 hlast hs2135 hs2360; omega
    clear A2369
    have l2373 := L2 (1) (s 5 + q) (by clear * - hs2372; omega) (by clear * - hs2372; omega)
    have l2374 := L2 (1) (s 5 + q - 1) (by clear * - hs2372; omega) (by clear * - hs2372; omega)
    have A2375 := loc2t (s 6 + q)
    have w2376 := Wc (s 6) (s 6 + q) (by ring)
    have w2377 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m4 m5 m6 m7 hlast j5 j6 p5 p6 g5 g6 w2133 hs2135 l2355 hs2360 w2376 w2377 A2375; rcases A2375 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2378 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2379 := loc2t (s 1 + q)
  have w2380 := Wc (s 1) (s 1 + q) (by ring)
  have w2381 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2382 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) ∨ s 1 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 j5 j7 p1 p2 p3 p5 p7 p0 g0 g1 g2 g3 g5 g7 w2380 w2381 A2379; rcases A2379 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2379
  rcases hs2382 with hs2382 | hs2382 | hs2382 | hs2382 | hs2382 | hs2382
  ·
    have l2383 := L2 (0) (s 1 + q) (by clear * - hs2382; omega) (by clear * - hs2382; omega)
    have l2384 := L2 (0) (s 1 + q - 1) (by clear * - hs2382; omega) (by clear * - hs2382; omega)
    have A2385 := loc2u (s 4 - q)
    have w2386 := Wc (s 4 - q) (s 4) (by ring)
    have w2387 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2388 : ((s 2 + 0 * K) < s 4 - q ∧ s 4 - q < (s 3 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 hlast j1 j3 j4 p3 p4 g1 g3 g4 w2381 hs2382 l2384 w2386 w2387 A2385; rcases A2385 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2385
    have l2389 := L2 (0) (s 4 - q) (by clear * - hs2388; omega) (by clear * - hs2388; omega)
    have l2390 := L2 (0) (s 4 - q - 1) (by clear * - hs2388; omega) (by clear * - hs2388; omega)
    have A2391 := loc2t (s 6 + q)
    have w2392 := Wc (s 6) (s 6 + q) (by ring)
    have w2393 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2394 : s 6 + q = (s 1 + 1 * K) := by clear * - hA m0 m3 m4 m5 m6 m7 hlast j0 j5 j7 p1 p5 p6 p7 p0 g0 g5 g7 w2381 hs2382 l2384 w2386 l2389 w2392 w2393 A2391; rcases A2391 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2391
    have l2395 := L1 (1) (s 6 + q) (by clear * - hs2394; omega) (by clear * - m1 hs2394; omega)
    have l2396 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs2394; omega) (by clear * - hs2394; omega)
    have A2397 := loc2t (s 4 + q)
    have w2398 := Wc (s 4) (s 4 + q) (by ring)
    have w2399 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2400 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m0 m1 m4 m5 m6 j0 j4 j7 p1 p7 p0 g0 g4 g7 w2381 l2384 w2386 hs2388 l2389 hs2394 w2399 A2397; rcases A2397 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2397
    have l2401 := L0 (1) (s 4 + q) (by clear * - hs2400; omega) (by clear * - hs2400; omega)
    have l2402 := L0 (1) (s 4 + q - 1) (by clear * - hs2400; omega) (by clear * - hs2400; omega)
    have A2403 := loc2t (s 5 + q)
    have w2404 := Wc (s 5) (s 5 + q) (by ring)
    have w2405 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2406 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 hs2394 hs2400; omega
    clear A2403
    have l2407 := L0 (1) (s 5 + q) (by clear * - hs2406; omega) (by clear * - hs2406; omega)
    have l2408 := L0 (1) (s 5 + q - 1) (by clear * - hs2406; omega) (by clear * - hs2406; omega)
    have A2409 := loc2u (s 1 - q)
    have w2410 := Wc (s 1 - q) (s 1) (by ring)
    have w2411 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2412 : s 1 - q = (s 6 - 1 * K) := by clear * - hs2394; omega
    clear A2409
    have l2413 := L6 (-1) (s 1 - q) (by clear * - hs2412; omega) (by clear * - m6 hs2412; omega)
    have l2414 := L5 (-1) (s 1 - q - 1) (by clear * - hs2406; omega) (by clear * - hs2394; omega)
    have A2415 := loc2u (s 5 - q)
    have w2416 := Wc (s 5 - q) (s 5) (by ring)
    have w2417 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    have hs2418 : ((s 2 + 0 * K) < s 5 - q ∧ s 5 - q < (s 3 + 0 * K)) := by clear * - hA m3 m4 m5 hs2382 hs2388 hs2394; omega
    clear A2415
    have l2419 := L2 (0) (s 5 - q) (by clear * - hs2418; omega) (by clear * - hs2418; omega)
    have l2420 := L2 (0) (s 5 - q - 1) (by clear * - hs2418; omega) (by clear * - hs2418; omega)
    have A2421 := loc2u (s 6 - q)
    have w2422 := Wc (s 6 - q) (s 6) (by ring)
    have w2423 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    exfalso; (clear * - hA m3 m6 m7 hlast j0 j5 j7 p1 p5 p6 p7 p0 g0 g5 g7 w2381 hs2382 l2384 w2386 l2389 hs2394 hs2400 w2422 w2423 A2421; rcases A2421 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2424 := L4 (0) (s 1 + q) (by clear * - hs2382; omega) (by clear * - m4 hs2382; omega)
    have l2425 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2382; omega) (by clear * - hs2382; omega)
    have A2426 := loc2u (s 4 - q)
    have w2427 := Wc (s 4 - q) (s 4) (by ring)
    have w2428 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2429 : s 4 - q = (s 1 + 0 * K) := by clear * - hs2382; omega
    clear A2426
    have l2430 := L1 (0) (s 4 - q) (by clear * - hs2382; omega) (by clear * - m1 hs2382; omega)
    have l2431 := L0 (0) (s 4 - q - 1) (by clear * - m0 hs2382; omega) (by clear * - hs2382; omega)
    have A2432 := loc2t (s 4 + q)
    have w2433 := Wc (s 4) (s 4 + q) (by ring)
    have w2434 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2435 : ((s 5 + 0 * K) < s 4 + q ∧ s 4 + q < (s 6 + 0 * K)) ∨ s 4 + q = (s 6 + 0 * K) ∨ ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j4 j7 p1 p4 p7 p0 g0 g4 g7 w2381 hs2382 l2425 w2433 w2434 A2432; rcases A2432 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2432
    rcases hs2435 with hs2435 | hs2435 | hs2435 | hs2435
    ·
      have l2436 := L5 (0) (s 4 + q) (by clear * - hs2435; omega) (by clear * - hs2435; omega)
      have l2437 := L5 (0) (s 4 + q - 1) (by clear * - hs2435; omega) (by clear * - hs2435; omega)
      have A2438 := loc2t (s 6 + q)
      have w2439 := Wc (s 6) (s 6 + q) (by ring)
      have w2440 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs2441 : ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) := by clear * - hA m0 m6 m7 hlast j0 j2 j3 j4 j5 j7 k5 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g4 g7 w2381 hs2382 l2425 w2434 hs2435 l2437 w2439 w2440 A2438; rcases A2438 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2438
      have l2442 := L2 (1) (s 6 + q) (by clear * - hs2441; omega) (by clear * - hs2441; omega)
      have l2443 := L2 (1) (s 6 + q - 1) (by clear * - hs2441; omega) (by clear * - hs2441; omega)
      have e0 : v 0 = -1 := by clear * - j0 j2 j7 p1 p2 p4 p7 p0 g0 g2 g7 w2380 w2381 l2424 l2425 w2433 w2434 l2436 l2437 w2439 l2442; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j7 p1 p2 p4 p7 p0 g0 g2 g7 w2380 w2381 l2424 l2425 w2433 w2434 l2436 l2437 w2439 l2442; omega
      have e2 : v 2 = -1 := by clear * - j2 j3 p2 p3 p4 g2 g3 w2380 l2424 w2433 w2434 l2436 l2437; omega
      have e3 : v 3 = -1 := by clear * - j2 j3 p2 p3 p4 g2 g3 w2380 l2424 w2433 w2434 l2436 l2437; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2433 w2434 l2436 l2437; omega
      have e5 : v 5 = -1 := by clear * - j5 p5 g5 w2433 l2436; omega
      have e6 : v 6 = 1 := by clear * - j2 j6 p2 p6 g2 g6 w2380 l2424 w2433 l2436 w2439 l2442; omega
      have e7 : v 7 = -1 := by clear * - j0 j3 j7 k3 p1 p3 p7 p0 g7 w2381 l2425 w2439 l2442; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T8
    ·
      have l2444 := L6 (0) (s 4 + q) (by clear * - hs2435; omega) (by clear * - m6 hs2435; omega)
      have l2445 := L5 (0) (s 4 + q - 1) (by clear * - m5 hs2435; omega) (by clear * - hs2435; omega)
      have A2446 := loc2t (s 0 + q)
      have w2447 := Wc (s 0) (s 0 + q) (by ring)
      have w2448 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs2449 : s 0 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - hq2 m0 m1 m4 m6 m7 hlast j0 j2 j3 j5 j7 k5 p2 p3 p4 p5 p7 p0 g2 g3 g7 hs2382 w2433 w2434 hs2435 l2444 l2445 w2447 A2446; rcases A2446 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2446
      rcases hs2449 with hs2449 | hs2449
      ·
        have l2450 := L3 (0) (s 0 + q) (by clear * - hs2449; omega) (by clear * - m0 hs2382; omega)
        have l2451 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2449; omega) (by clear * - hs2449; omega)
        have A2452 := loc2t (s 6 + q)
        have w2453 := Wc (s 6) (s 6 + q) (by ring)
        have w2454 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs2455 : ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) := by clear * - hA m0 m4 m5 m6 m7 hlast j2 j3 p2 p3 p4 p6 g2 g3 hs2382 w2434 hs2435 l2445 hs2449 w2454 A2452; rcases A2452 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A2452
        have l2456 := L2 (1) (s 6 + q) (by clear * - hs2455; omega) (by clear * - hs2455; omega)
        have l2457 := L2 (1) (s 6 + q - 1) (by clear * - hs2455; omega) (by clear * - hs2455; omega)
        have e0 : v 0 = -1 := by clear * - j0 j7 p1 p4 p6 p7 p0 g0 g7 w2381 l2425 w2434 l2445 w2453 w2454 l2456 l2457; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j5 j7 k5 p1 p2 p4 p5 p6 p7 p0 g0 g2 g7 w2380 w2381 l2424 l2425 w2434 l2445 w2453 w2454 l2456 l2457; omega
        have e2 : v 2 = -1 := by clear * - j0 j2 j5 j7 k5 p1 p2 p4 p5 p7 p0 g2 g7 w2380 w2381 l2424 l2425 w2434 l2445 w2453 l2456; omega
        have e3 : v 3 = -1 := by clear * - j3 p3 p4 p6 g3 w2434 l2445 w2454 l2457; omega
        have e4 : v 4 = 1 := by clear * - j0 j4 j5 j7 k5 p1 p4 p5 p6 p7 p0 g4 g7 w2381 l2425 w2434 l2445 w2453 w2454 l2456 l2457; omega
        have e5 : v 5 = -1 := by clear * - j0 j7 k5 p1 p4 p6 p7 p0 g5 g7 w2381 l2425 w2434 l2445 w2453 w2454 l2456 l2457; omega
        have e6 : v 6 = 1 := by clear * - j6 g6 w2453 w2454 l2456 l2457; omega
        have e7 : v 7 = -1 := by clear * - j0 j7 k7 p1 p4 p6 p7 p0 g7 w2381 l2425 w2434 l2445 w2453 w2454 l2456 l2457; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T8
      ·
        have l2458 := L3 (0) (s 0 + q) (by clear * - hs2449; omega) (by clear * - hs2449; omega)
        have l2459 := L3 (0) (s 0 + q - 1) (by clear * - hs2449; omega) (by clear * - hs2449; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2381 l2425 w2448 l2459; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j5 k5 p1 p2 p3 p4 p5 g2 g3 w2380 w2381 l2424 l2425 w2434 l2445 w2448 l2459; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2381 l2425 w2448 l2459; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p1 g3 w2381 l2425 w2448 l2459; omega
        have e4 : v 4 = 1 := by clear * - j0 j4 j5 k5 p1 p5 g4 w2381 l2425 w2434 l2445 w2448 l2459; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w2381 l2425 w2448 l2459; omega
        have e6 : v 6 = 1 := by clear * - j0 j5 j6 k5 p1 p5 p6 g6 w2381 l2425 w2433 l2444 w2448 l2459; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2381 l2425 w2448 l2459; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T8
    ·
      have l2460 := L7 (0) (s 4 + q) (by clear * - hs2435; omega) (by clear * - hs2435; omega)
      have l2461 := L7 (0) (s 4 + q - 1) (by clear * - hs2435; omega) (by clear * - hs2435; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p4 p0 g0 w2381 l2425 w2434 l2461; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p4 p0 g0 g2 g3 w2380 w2381 l2424 l2425 w2433 w2434 l2460 l2461; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p4 p0 g2 w2381 l2425 w2434 l2461; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p4 p0 g3 w2381 l2425 w2434 l2461; omega
      have e4 : v 4 = 1 := by clear * - j4 g4 w2433 w2434 l2460 l2461; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p4 p0 g5 w2381 l2425 w2434 l2461; omega
      have e6 : v 6 = 1 := by clear * - j0 j2 j3 j5 j6 j7 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g6 w2380 w2381 l2424 l2425 w2434 l2461; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p4 p0 g7 w2381 l2425 w2434 l2461; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T8
    ·
      have l2462 := L0 (1) (s 4 + q) (by clear * - hs2435; omega) (by clear * - hs2435; omega)
      have l2463 := L0 (1) (s 4 + q - 1) (by clear * - hs2435; omega) (by clear * - hs2435; omega)
      have A2464 := loc2t (s 6 + q)
      have w2465 := Wc (s 6) (s 6 + q) (by ring)
      have w2466 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs2467 : s 6 + q = (s 1 + 1 * K) := by clear * - hq1 m4 m5 m6 m7 hlast j0 j1 j3 j5 j7 p1 p3 p5 p6 p7 p0 g0 g1 g3 g5 g7 w2433 hs2435 l2462 w2465 w2466 A2464; rcases A2464 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A2464
      have l2468 := L1 (1) (s 6 + q) (by clear * - hs2467; omega) (by clear * - m1 hs2467; omega)
      have l2469 := L0 (1) (s 6 + q - 1) (by clear * - m4 m5 hs2435; omega) (by clear * - hs2467; omega)
      have A2470 := loc2t (s 5 + q)
      have w2471 := Wc (s 5) (s 5 + q) (by ring)
      have w2472 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs2473 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 hs2435 hs2467; omega
      clear A2470
      have l2474 := L0 (1) (s 5 + q) (by clear * - hs2473; omega) (by clear * - hs2473; omega)
      have l2475 := L0 (1) (s 5 + q - 1) (by clear * - hs2473; omega) (by clear * - hs2473; omega)
      have A2476 := loc2u (s 1 - q)
      have w2477 := Wc (s 1 - q) (s 1) (by ring)
      have w2478 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs2479 : s 1 - q = (s 6 - 1 * K) := by clear * - hs2467; omega
      clear A2476
      have l2480 := L6 (-1) (s 1 - q) (by clear * - hs2467; omega) (by clear * - m6 hs2467; omega)
      have l2481 := L5 (-1) (s 1 - q - 1) (by clear * - hs2473; omega) (by clear * - hs2467; omega)
      have A2482 := loc2u (s 6 - q)
      have w2483 := Wc (s 6 - q) (s 6) (by ring)
      have w2484 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
      exfalso; (clear * - hq1 m6 m7 hlast j0 j2 j4 j5 j7 p2 p4 p5 p6 p7 p0 g0 g2 g4 g5 g7 w2433 hs2435 l2462 hs2467 w2483 w2484 A2482; rcases A2482 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2485 := L4 (0) (s 1 + q) (by clear * - hs2382; omega) (by clear * - hs2382; omega)
    have l2486 := L4 (0) (s 1 + q - 1) (by clear * - hs2382; omega) (by clear * - hs2382; omega)
    have A2487 := loc2t (s 6 + q)
    have w2488 := Wc (s 6) (s 6 + q) (by ring)
    have w2489 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2490 : s 6 + q = (s 1 + 1 * K) := by clear * - m0 m1 m2 m3 m5 m6 m7 hlast j0 j3 j4 j5 j7 k3 p1 p3 p4 p5 p6 p7 p0 g0 g4 g5 g7 w2381 hs2382 l2486 w2488 w2489 A2487; rcases A2487 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2487
    have l2491 := L1 (1) (s 6 + q) (by clear * - hs2490; omega) (by clear * - m1 hs2490; omega)
    have l2492 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs2490; omega) (by clear * - hs2490; omega)
    have A2493 := loc2u (s 1 - q)
    have w2494 := Wc (s 1 - q) (s 1) (by ring)
    have w2495 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2496 : s 1 - q = (s 6 - 1 * K) := by clear * - hs2490; omega
    clear A2493
    have l2497 := L6 (-1) (s 1 - q) (by clear * - hs2496; omega) (by clear * - m6 hs2490; omega)
    have l2498 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs2490; omega) (by clear * - hs2490; omega)
    have A2499 := loc2u (s 4 - q)
    have w2500 := Wc (s 4 - q) (s 4) (by ring)
    have w2501 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs2502 : ((s 0 + 0 * K) < s 4 - q ∧ s 4 - q < (s 1 + 0 * K)) := by clear * - m0 m1 m2 m3 m5 m6 j0 j2 j3 j7 p1 p2 p3 p4 p7 p0 g0 g2 g3 g7 w2380 w2381 hs2382 l2485 l2486 hs2496 w2501 A2499; rcases A2499 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2499
    have l2503 := L0 (0) (s 4 - q) (by clear * - hs2502; omega) (by clear * - hs2382; omega)
    have l2504 := L0 (0) (s 4 - q - 1) (by clear * - hs2502; omega) (by clear * - hs2382; omega)
    have A2505 := loc2u (s 6 - q)
    have w2506 := Wc (s 6 - q) (s 6) (by ring)
    have w2507 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
    exfalso; (clear * - m5 m6 m7 hlast j0 j1 j2 j3 j4 j5 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w2381 hs2382 l2486 hs2490 hs2502 w2506 w2507 A2505; rcases A2505 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2508 := L5 (0) (s 1 + q) (by clear * - hs2382; omega) (by clear * - hs2382; omega)
    have l2509 := L5 (0) (s 1 + q - 1) (by clear * - hs2382; omega) (by clear * - hs2382; omega)
    have A2510 := loc2t (s 4 + q)
    have w2511 := Wc (s 4) (s 4 + q) (by ring)
    have w2512 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m6 m7 hlast j0 j2 j3 j5 j7 k5 p2 p3 p4 p5 p7 p0 g2 g3 g5 g7 w2380 hs2382 l2508 w2511 w2512 A2510; rcases A2510 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2513 := L6 (0) (s 1 + q) (by clear * - hs2382; omega) (by clear * - m6 hs2382; omega)
    have l2514 := L5 (0) (s 1 + q - 1) (by clear * - m5 hs2382; omega) (by clear * - hs2382; omega)
    have A2515 := loc2t (s 6 + q)
    have w2516 := Wc (s 6) (s 6 + q) (by ring)
    have w2517 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2518 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j7 p1 p6 p7 p0 g0 g7 w2381 hs2382 l2514 w2516 w2517 A2515; rcases A2515 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2515
    have l2519 := L7 (0) (s 6 + q) (by clear * - hs2518; omega) (by clear * - hs2518; omega)
    have l2520 := L7 (0) (s 6 + q - 1) (by clear * - hs2518; omega) (by clear * - hs2518; omega)
    have A2521 := loc2t (s 3 + q)
    have w2522 := Wc (s 3) (s 3 + q) (by ring)
    have w2523 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2524 : s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 j0 j4 j5 j7 k5 p1 p4 p5 p7 p0 g4 g7 w2381 hs2382 l2514 hs2518 w2522 A2521; rcases A2521 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2521
    rcases hs2524 with hs2524 | hs2524
    ·
      have l2525 := L7 (0) (s 3 + q) (by clear * - hs2524; omega) (by clear * - m3 m4 m5 hs2518; omega)
      have l2526 := L6 (0) (s 3 + q - 1) (by clear * - m1 m2 hs2382; omega) (by clear * - hs2524; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p6 p0 g0 w2381 l2514 w2517 l2520; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p6 p0 g0 g2 g3 w2380 w2381 l2513 l2514 w2516 w2517 l2519 l2520 w2522 l2525; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p6 p0 g2 w2381 l2514 w2517 l2520; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p6 p0 g3 w2381 l2514 w2517 l2520; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 k5 p1 p4 p5 p0 g4 w2381 l2514 w2522 l2525; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p6 p0 g5 w2381 l2514 w2517 l2520; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w2516 w2517 l2519 l2520; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p6 p0 g7 w2381 l2514 w2517 l2520; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T8
    ·
      have l2527 := L7 (0) (s 3 + q) (by clear * - hs2524; omega) (by clear * - hs2524; omega)
      have l2528 := L7 (0) (s 3 + q - 1) (by clear * - hs2524; omega) (by clear * - hs2524; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p6 p0 g0 w2381 l2514 w2517 l2520; omega
      have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 p1 p2 p3 p6 p0 g0 g2 g3 w2380 w2381 l2513 l2514 w2516 w2517 l2519 l2520 w2522 l2527; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p6 p0 g2 w2381 l2514 w2517 l2520; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p1 p6 p0 g3 w2381 l2514 w2517 l2520; omega
      have e4 : v 4 = 1 := by clear * - j0 j4 j5 k5 p1 p4 p5 p0 g4 w2381 l2514 w2522 l2527; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p6 p0 g5 w2381 l2514 w2517 l2520; omega
      have e6 : v 6 = 1 := by clear * - j6 g6 w2516 w2517 l2519 l2520; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p6 p0 g7 w2381 l2514 w2517 l2520; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T8
  ·
    have l2529 := L7 (0) (s 1 + q) (by clear * - hs2382; omega) (by clear * - hs2382; omega)
    have l2530 := L7 (0) (s 1 + q - 1) (by clear * - hs2382; omega) (by clear * - hs2382; omega)
    have A2531 := loc2t (s 4 + q)
    have w2532 := Wc (s 4) (s 4 + q) (by ring)
    have w2533 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2534 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j3 p2 p3 p4 g2 g3 w2380 hs2382 l2529 w2533 A2531; rcases A2531 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2531
    have l2535 := L0 (1) (s 4 + q) (by clear * - hs2534; omega) (by clear * - hs2534; omega)
    have l2536 := L0 (1) (s 4 + q - 1) (by clear * - hs2534; omega) (by clear * - hs2534; omega)
    have A2537 := loc2t (s 5 + q)
    have w2538 := Wc (s 5) (s 5 + q) (by ring)
    have w2539 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2540 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hq1 m4 m5 m6 hs2382 hs2534; omega
    clear A2537
    have l2541 := L0 (1) (s 5 + q) (by clear * - hs2540; omega) (by clear * - hs2540; omega)
    have l2542 := L0 (1) (s 5 + q - 1) (by clear * - hs2540; omega) (by clear * - hs2540; omega)
    have A2543 := loc2t (s 6 + q)
    have w2544 := Wc (s 6) (s 6 + q) (by ring)
    have w2545 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j7 p7 p0 g0 g7 hs2382 hs2534 w2544 A2543; rcases A2543 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2546 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2547 := loc2t (s 0 + q)
  have w2548 := Wc (s 0) (s 0 + q) (by ring)
  have w2549 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2550 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 g7 w2548 w2549 A2547; rcases A2547 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2547
  rcases hs2550 with hs2550 | hs2550 | hs2550
  ·
    have l2551 := L2 (0) (s 0 + q) (by clear * - hs2550; omega) (by clear * - m2 hs2550; omega)
    have l2552 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2550; omega) (by clear * - hs2550; omega)
    have A2553 := loc2u (s 0 - q)
    have w2554 := Wc (s 0 - q) (s 0) (by ring)
    have w2555 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2556 : s 0 - q = (s 5 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g6 g7 w2548 hs2550 l2551 w2554 w2555 A2553; rcases A2553 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2553
    have l2557 := L5 (-1) (s 0 - q) (by clear * - hs2556; omega) (by clear * - m5 hs2556; omega)
    have l2558 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs2556; omega) (by clear * - hs2556; omega)
    have A2559 := loc2t (s 2 + q)
    have w2560 := Wc (s 2) (s 2 + q) (by ring)
    have w2561 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2562 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j6 j7 p2 p6 p7 p0 g6 g7 w2548 w2549 hs2550 l2551 l2552 w2554 hs2556 l2557 w2560 w2561 A2559; rcases A2559 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2559
    have l2563 := L6 (0) (s 2 + q) (by clear * - hs2562; omega) (by clear * - hs2562; omega)
    have l2564 := L6 (0) (s 2 + q - 1) (by clear * - hs2562; omega) (by clear * - hs2562; omega)
    have A2565 := loc2t (s 3 + q)
    have w2566 := Wc (s 3) (s 3 + q) (by ring)
    have w2567 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m4 m5 j1 j3 j7 p1 p2 p3 p7 g1 g3 g7 w2548 l2551 hs2556 w2561 hs2562 l2564 w2566 A2565; rcases A2565 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2568 := L3 (0) (s 0 + q) (by clear * - hs2550; omega) (by clear * - m3 hs2550; omega)
    have l2569 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2550; omega) (by clear * - hs2550; omega)
    have A2570 := loc2t (s 6 + q)
    have w2571 := Wc (s 6) (s 6 + q) (by ring)
    have w2572 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2573 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j2 j6 j7 p2 p7 p0 g2 g6 g7 w2549 hs2550 l2569 w2571 w2572 A2570; rcases A2570 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2570
    have l2574 := L0 (1) (s 6 + q) (by clear * - hs2573; omega) (by clear * - hs2573; omega)
    have l2575 := L0 (1) (s 6 + q - 1) (by clear * - hs2573; omega) (by clear * - hs2573; omega)
    have A2576 := loc2u (s 0 - q)
    have w2577 := Wc (s 0 - q) (s 0) (by ring)
    have w2578 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2579 : s 0 - q = (s 5 - 1 * K) := by clear * - hq1 m1 m2 m3 m4 j6 j7 p7 p0 g6 g7 w2548 hs2550 l2568 w2572 hs2573 l2575 w2577 w2578 A2576; rcases A2576 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2576
    have l2580 := L5 (-1) (s 0 - q) (by clear * - hs2579; omega) (by clear * - hs2573; omega)
    have l2581 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs2579; omega) (by clear * - hs2579; omega)
    have A2582 := loc2t (s 3 + q)
    have w2583 := Wc (s 3) (s 3 + q) (by ring)
    have w2584 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2585 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m6 j0 j4 j5 j6 j7 k5 p3 p4 p5 p6 p7 p0 g4 g6 g7 w2548 w2549 hs2550 l2568 l2569 hs2573 hs2579 w2583 w2584 A2582; rcases A2582 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2582
    have l2586 := L6 (0) (s 3 + q) (by clear * - hs2585; omega) (by clear * - hs2585; omega)
    have l2587 := L6 (0) (s 3 + q - 1) (by clear * - hs2585; omega) (by clear * - hs2585; omega)
    have A2588 := loc2t (s 1 + q)
    have w2589 := Wc (s 1) (s 1 + q) (by ring)
    have w2590 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2591 : s 1 + q = (s 4 + 0 * K) := by clear * - m1 m2 m3 m4 m5 j2 j3 j6 p1 p2 p3 p6 g2 g3 g6 hs2550 w2572 hs2573 l2575 w2583 hs2585 l2586 w2589 w2590 A2588; rcases A2588 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2588
    have l2592 := L4 (0) (s 1 + q) (by clear * - hs2591; omega) (by clear * - m4 hs2591; omega)
    have l2593 := L3 (0) (s 1 + q - 1) (by clear * - hs2550 hs2573; omega) (by clear * - hs2591; omega)
    have A2594 := loc2t (s 2 + q)
    have w2595 := Wc (s 2) (s 2 + q) (by ring)
    have w2596 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2597 : ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) := by clear * - m1 m2 m4 m5 j2 j3 j6 p3 p6 g2 g3 g6 hs2550 hs2573 w2583 hs2585 l2586 hs2591 w2595 w2596 A2594; rcases A2594 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2594
    have l2598 := L4 (0) (s 2 + q) (by clear * - hs2597; omega) (by clear * - hs2597; omega)
    have l2599 := L4 (0) (s 2 + q - 1) (by clear * - hs2597; omega) (by clear * - hs2597; omega)
    have A2600 := loc2t (s 5 + q)
    have w2601 := Wc (s 5) (s 5 + q) (by ring)
    have w2602 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2603 : s 5 + q = (s 0 + 1 * K) := by clear * - hs2579; omega
    clear A2600
    have l2604 := L0 (1) (s 5 + q) (by clear * - hs2579; omega) (by clear * - m5 hs2573; omega)
    have l2605 := L7 (0) (s 5 + q - 1) (by clear * - m7 hlast hs2579; omega) (by clear * - hs2579; omega)
    have A2606 := loc2t (s 7 + q)
    have w2607 := Wc (s 7) (s 7 + q) (by ring)
    have w2608 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2609 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by clear * - hA m7 hlast hs2550 hs2579 hs2585 hs2597; omega
    clear A2606
    have l2610 := L2 (1) (s 7 + q) (by clear * - hs2609; omega) (by clear * - hs2609; omega)
    have l2611 := L2 (1) (s 7 + q - 1) (by clear * - hs2609; omega) (by clear * - hs2609; omega)
    have A2612 := loc2u (s 1 - q)
    have w2613 := Wc (s 1 - q) (s 1) (by ring)
    have w2614 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (clear * - m5 j2 j3 p2 p3 g2 g3 hs2550 hs2573 w2583 l2586 hs2591 hs2597 hs2609 w2613 A2612; rcases A2612 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2615 := L5 (0) (s 0 + q) (by clear * - hs2550; omega) (by clear * - m5 hs2550; omega)
    have l2616 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2550; omega) (by clear * - hs2550; omega)
    have A2617 := loc2t (s 5 + q)
    have w2618 := Wc (s 5) (s 5 + q) (by ring)
    have w2619 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 j6 j7 p5 p6 p7 p0 g6 g7 w2549 hs2550 l2616 w2618 w2619 A2617; rcases A2617 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2620 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2621 := loc2t (s 5 + q)
  have w2622 := Wc (s 5) (s 5 + q) (by ring)
  have w2623 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
  have hs2624 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) ∨ s 5 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 5 + q ∧ s 5 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 5 + q ∧ s 5 + q < (s 3 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j4 j5 j6 j7 k2 p2 p4 p5 p6 p7 p0 g2 g4 g5 g6 g7 w2622 w2623 A2621; rcases A2621 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2621
  rcases hs2624 with hs2624 | hs2624 | hs2624 | hs2624
  ·
    have l2625 := L6 (0) (s 5 + q) (by clear * - hs2624; omega) (by clear * - hs2624; omega)
    have l2626 := L6 (0) (s 5 + q - 1) (by clear * - hs2624; omega) (by clear * - hs2624; omega)
    have A2627 := loc2t (s 3 + q)
    have w2628 := Wc (s 3) (s 3 + q) (by ring)
    have w2629 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2630 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m7 hlast j4 j5 p4 p5 g4 g5 w2622 hs2624 l2625 w2628 A2627; rcases A2627 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2627
    have l2631 := L3 (0) (s 3 + q) (by clear * - hs2630; omega) (by clear * - hs2630; omega)
    have l2632 := L3 (0) (s 3 + q - 1) (by clear * - hs2630; omega) (by clear * - hs2630; omega)
    have A2633 := loc2t (s 0 + q)
    have w2634 := Wc (s 0) (s 0 + q) (by ring)
    have w2635 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2636 : ((s 3 + 0 * K) < s 0 + q ∧ s 0 + q < (s 4 + 0 * K)) := by clear * - hA m0 m1 m2 m4 m7 hlast hs2624 hs2630; omega
    clear A2633
    have l2637 := L3 (0) (s 0 + q) (by clear * - hs2636; omega) (by clear * - hs2636; omega)
    have l2638 := L3 (0) (s 0 + q - 1) (by clear * - hs2636; omega) (by clear * - hs2636; omega)
    have A2639 := loc2t (s 1 + q)
    have w2640 := Wc (s 1) (s 1 + q) (by ring)
    have w2641 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m7 hlast j2 j3 p2 p3 g2 g3 hs2624 hs2630 w2640 A2639; rcases A2639 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2642 := L1 (1) (s 5 + q) (by clear * - hs2624; omega) (by clear * - m1 hs2624; omega)
    have l2643 := L0 (1) (s 5 + q - 1) (by clear * - m0 hs2624; omega) (by clear * - hs2624; omega)
    have A2644 := loc2t (s 0 + q)
    have w2645 := Wc (s 0) (s 0 + q) (by ring)
    have w2646 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2647 : s 0 + q = (s 3 + 0 * K) := by clear * - hq1 m0 m1 m5 m6 m7 hlast j0 j2 j3 j4 j6 j7 k2 k3 p2 p3 p4 p5 p6 p7 p0 g4 g6 g7 w2622 w2623 hs2624 l2642 l2643 w2645 w2646 A2644; rcases A2644 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2644
    have l2648 := L3 (0) (s 0 + q) (by clear * - hs2647; omega) (by clear * - m3 hs2647; omega)
    have l2649 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2647; omega) (by clear * - hs2647; omega)
    have A2650 := loc2t (s 1 + q)
    have w2651 := Wc (s 1) (s 1 + q) (by ring)
    have w2652 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m5 j0 j2 j3 j4 j6 j7 k2 k3 p2 p3 p4 p5 p6 p7 p0 g4 g6 g7 w2622 w2623 hs2624 l2642 l2643 hs2647 w2651 A2650; rcases A2650 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2653 := L1 (1) (s 5 + q) (by clear * - hs2624; omega) (by clear * - hs2624; omega)
    have l2654 := L1 (1) (s 5 + q - 1) (by clear * - hs2624; omega) (by clear * - hs2624; omega)
    have A2655 := loc2t (s 1 + q)
    have w2656 := Wc (s 1) (s 1 + q) (by ring)
    have w2657 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2658 : s 1 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m2 m3 m5 m6 m7 hlast j0 j2 j6 j7 k2 p1 p2 p6 p7 p0 g2 g6 g7 w2622 hs2624 l2653 w2656 w2657 A2655; rcases A2655 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2655
    have l2659 := L4 (0) (s 1 + q) (by clear * - hs2658; omega) (by clear * - hq1 hs2624; omega)
    have l2660 := L3 (0) (s 1 + q - 1) (by clear * - m3 hs2658; omega) (by clear * - hs2658; omega)
    have A2661 := loc2t (s 4 + q)
    have w2662 := Wc (s 4) (s 4 + q) (by ring)
    have w2663 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2664 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m5 m6 m7 hlast j0 j2 j6 j7 k2 k3 p1 p2 p4 p5 p6 p7 p0 g3 g6 g7 w2622 w2623 hs2624 l2653 l2654 w2657 hs2658 l2660 w2662 w2663 A2661; rcases A2661 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2661
    have l2665 := L7 (0) (s 4 + q) (by clear * - hs2664; omega) (by clear * - hs2664; omega)
    have l2666 := L7 (0) (s 4 + q - 1) (by clear * - hs2664; omega) (by clear * - hs2664; omega)
    have A2667 := loc2u (s 0 - q)
    have w2668 := Wc (s 0 - q) (s 0) (by ring)
    have w2669 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - m0 m2 m3 m5 m6 j0 j4 p0 g0 g4 hs2624 w2663 hs2664 l2666 w2668 A2667; rcases A2667 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2670 := L2 (1) (s 5 + q) (by clear * - hs2624; omega) (by clear * - hs2624; omega)
    have l2671 := L2 (1) (s 5 + q - 1) (by clear * - hs2624; omega) (by clear * - hs2624; omega)
    have A2672 := loc2t (s 0 + q)
    have w2673 := Wc (s 0) (s 0 + q) (by ring)
    have w2674 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m5 m6 m7 hlast j0 j3 j4 j5 j6 j7 k3 p3 p4 p5 p6 p7 p0 g4 g5 g6 g7 w2622 hs2624 l2670 w2673 A2672; rcases A2672 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2675 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2676 := loc2t (s 0 + q)
  have w2677 := Wc (s 0) (s 0 + q) (by ring)
  have w2678 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2679 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w2677 w2678 A2676; rcases A2676 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2676
  rcases hs2679 with hs2679 | hs2679 | hs2679
  ·
    have l2680 := L2 (0) (s 0 + q) (by clear * - hs2679; omega) (by clear * - m2 hs2679; omega)
    have l2681 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2679; omega) (by clear * - hs2679; omega)
    have A2682 := loc2u (s 0 - q)
    have w2683 := Wc (s 0 - q) (s 0) (by ring)
    have w2684 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2685 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 hq2 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g7 w2677 hs2679 l2680 w2683 w2684 A2682; rcases A2682 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2682
    have l2686 := L6 (-1) (s 0 - q) (by clear * - hs2685; omega) (by clear * - m6 hs2685; omega)
    have l2687 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2685; omega) (by clear * - hs2685; omega)
    have A2688 := loc2t (s 2 + q)
    have w2689 := Wc (s 2) (s 2 + q) (by ring)
    have w2690 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2691 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 k3 k6 p3 p4 p5 p6 p7 p0 g4 g5 g7 w2677 hs2679 l2680 hs2685 w2689 A2688; rcases A2688 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2688
    have l2692 := L6 (0) (s 2 + q) (by clear * - hs2691; omega) (by clear * - hs2691; omega)
    have l2693 := L6 (0) (s 2 + q - 1) (by clear * - hs2691; omega) (by clear * - hs2691; omega)
    have A2694 := loc2t (s 3 + q)
    have w2695 := Wc (s 3) (s 3 + q) (by ring)
    have w2696 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 j2 j3 j7 p3 p7 g2 g3 g7 hs2685 w2690 hs2691 l2693 w2695 A2694; rcases A2694 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2697 := L3 (0) (s 0 + q) (by clear * - hs2679; omega) (by clear * - m3 hs2679; omega)
    have l2698 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2679; omega) (by clear * - hs2679; omega)
    have A2699 := loc2u (s 0 - q)
    have w2700 := Wc (s 0 - q) (s 0) (by ring)
    have w2701 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2702 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p0 g4 g5 g7 w2677 hs2679 l2697 w2700 w2701 A2699; rcases A2699 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2699
    have l2703 := L6 (-1) (s 0 - q) (by clear * - hs2702; omega) (by clear * - m6 hs2702; omega)
    have l2704 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs2702; omega) (by clear * - hs2702; omega)
    have A2705 := loc2t (s 3 + q)
    have w2706 := Wc (s 3) (s 3 + q) (by ring)
    have w2707 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2708 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j0 j4 j5 j6 j7 k6 p4 p5 p6 p7 p0 g4 g5 g7 w2677 hs2679 l2697 hs2702 w2706 A2705; rcases A2705 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2705
    have l2709 := L6 (0) (s 3 + q) (by clear * - hs2708; omega) (by clear * - hs2708; omega)
    have l2710 := L6 (0) (s 3 + q - 1) (by clear * - hs2708; omega) (by clear * - hs2708; omega)
    have A2711 := loc2t (s 1 + q)
    have w2712 := Wc (s 1) (s 1 + q) (by ring)
    have w2713 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2714 : s 1 + q = (s 4 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m7 hlast j0 j2 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 g2 g4 g5 w2678 l2698 w2706 w2707 hs2708 l2709 l2710 w2712 w2713 A2711; rcases A2711 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2711
    have l2715 := L4 (0) (s 1 + q) (by clear * - hs2714; omega) (by clear * - m4 hs2714; omega)
    have l2716 := L3 (0) (s 1 + q - 1) (by clear * - m0 hs2679; omega) (by clear * - hs2714; omega)
    have A2717 := loc2t (s 6 + q)
    have w2718 := Wc (s 6) (s 6 + q) (by ring)
    have w2719 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2720 : s 6 + q = (s 0 + 1 * K) := by clear * - hs2702; omega
    clear A2717
    have l2721 := L0 (1) (s 6 + q) (by clear * - hs2702; omega) (by clear * - m3 hs2679 hs2702 hs2714; omega)
    have l2722 := L7 (0) (s 6 + q - 1) (by clear * - m7 hlast hs2702; omega) (by clear * - hs2702; omega)
    have A2723 := loc2t (s 7 + q)
    have w2724 := Wc (s 7) (s 7 + q) (by ring)
    have w2725 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2726 : ((s 2 + 1 * K) < s 7 + q ∧ s 7 + q < (s 3 + 1 * K)) := by clear * - hA m3 m4 m5 m7 hlast j2 j3 p2 p3 p7 g2 g3 hs2679 hs2702 w2706 hs2708 l2709 hs2714 w2725 A2723; rcases A2723 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2723
    have l2727 := L2 (1) (s 7 + q) (by clear * - hs2726; omega) (by clear * - hs2726; omega)
    have l2728 := L2 (1) (s 7 + q - 1) (by clear * - hs2726; omega) (by clear * - hs2726; omega)
    have A2729 := loc2u (s 1 - q)
    have w2730 := Wc (s 1 - q) (s 1) (by ring)
    have w2731 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    exfalso; (clear * - m1 m3 m4 m5 j2 j3 p2 p3 g2 g3 hs2679 w2706 l2709 hs2714 hs2720 hs2726 w2730 A2729; rcases A2729 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2732 := L6 (0) (s 0 + q) (by clear * - hs2679; omega) (by clear * - m6 hs2679; omega)
    have l2733 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs2679; omega) (by clear * - hs2679; omega)
    have A2734 := loc2t (s 3 + q)
    have w2735 := Wc (s 3) (s 3 + q) (by ring)
    have w2736 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2737 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j4 j5 j6 k6 p4 p5 p6 p0 g4 g5 w2677 hs2679 l2732 w2735 A2734; rcases A2734 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2734
    have l2738 := L6 (0) (s 3 + q) (by clear * - hs2737; omega) (by clear * - hs2737; omega)
    have l2739 := L6 (0) (s 3 + q - 1) (by clear * - hs2737; omega) (by clear * - hs2737; omega)
    have A2740 := loc2t (s 1 + q)
    have w2741 := Wc (s 1) (s 1 + q) (by ring)
    have w2742 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j2 j3 p2 p3 g2 g3 hs2679 w2735 hs2737 l2738 w2741 A2740; rcases A2740 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2743 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2744 := loc2t (s 0 + q)
  have w2745 := Wc (s 0) (s 0 + q) (by ring)
  have w2746 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2747 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g6 w2745 w2746 A2744; rcases A2744 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2744
  rcases hs2747 with hs2747 | hs2747
  ·
    have l2748 := L2 (0) (s 0 + q) (by clear * - hs2747; omega) (by clear * - m2 hs2747; omega)
    have l2749 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2747; omega) (by clear * - hs2747; omega)
    have A2750 := loc2u (s 0 - q)
    have w2751 := Wc (s 0 - q) (s 0) (by ring)
    have w2752 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 hq2 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g6 w2745 hs2747 l2748 w2751 w2752 A2750; rcases A2750 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2753 := L3 (0) (s 0 + q) (by clear * - hs2747; omega) (by clear * - m3 hs2747; omega)
    have l2754 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2747; omega) (by clear * - hs2747; omega)
    have A2755 := loc2t (s 3 + q)
    have w2756 := Wc (s 3) (s 3 + q) (by ring)
    have w2757 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2758 : ((s 3 + 0 * K) < s 3 + q ∧ s 3 + q < (s 4 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j4 j5 j6 j7 k7 p4 p5 p6 p7 p0 g4 g5 g6 w2745 hs2747 l2753 w2756 A2755; rcases A2755 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2755
    have l2759 := L3 (0) (s 3 + q) (by clear * - hs2758; omega) (by clear * - hs2758; omega)
    have l2760 := L3 (0) (s 3 + q - 1) (by clear * - hs2758; omega) (by clear * - hs2758; omega)
    have A2761 := loc2t (s 1 + q)
    have w2762 := Wc (s 1) (s 1 + q) (by ring)
    have w2763 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m4 m5 m6 m7 hlast j0 j2 j4 j5 j6 j7 k7 p1 p2 p3 p4 p5 p6 p7 p0 g2 g4 g5 g6 w2746 l2754 w2757 hs2758 l2760 w2762 w2763 A2761; rcases A2761 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2764 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2765 := loc2t (s 0 + q)
  have w2766 := Wc (s 0) (s 0 + q) (by ring)
  have w2767 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs2768 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 3 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 j0 j1 j2 j3 j4 j5 j6 j7 k2 k3 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g6 g7 w2766 w2767 A2765; rcases A2765 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2765
  rcases hs2768 with hs2768 | hs2768
  ·
    have l2769 := L2 (0) (s 0 + q) (by clear * - hs2768; omega) (by clear * - m2 hs2768; omega)
    have l2770 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2768; omega) (by clear * - hs2768; omega)
    have A2771 := loc2t (s 2 + q)
    have w2772 := Wc (s 2) (s 2 + q) (by ring)
    have w2773 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 hq2 j0 j3 j4 j5 j6 j7 k3 p2 p3 p4 p5 p6 p7 p0 g4 g5 g6 g7 w2766 w2767 hs2768 l2769 l2770 w2772 w2773 A2771; rcases A2771 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2774 := L3 (0) (s 0 + q) (by clear * - hs2768; omega) (by clear * - m3 hs2768; omega)
    have l2775 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs2768; omega) (by clear * - hs2768; omega)
    have A2776 := loc2t (s 1 + q)
    have w2777 := Wc (s 1) (s 1 + q) (by ring)
    have w2778 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 hlast j2 j4 j5 j6 j7 p1 p2 p4 p5 p6 p7 p0 g2 g4 g5 g6 g7 w2766 w2767 hs2768 l2774 l2775 w2777 w2778 A2776; rcases A2776 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2779 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2780 := loc2t (s 1 + q)
  have w2781 := Wc (s 1) (s 1 + q) (by ring)
  have w2782 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs2783 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j1 j2 j4 j5 j6 j7 k2 p1 p2 p4 p5 p6 p7 p0 g0 g1 g4 g5 g6 g7 w2781 w2782 A2780; rcases A2780 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2780
  rcases hs2783 with hs2783 | hs2783
  ·
    have l2784 := L2 (0) (s 1 + q) (by clear * - hs2783; omega) (by clear * - hs2783; omega)
    have l2785 := L2 (0) (s 1 + q - 1) (by clear * - hs2783; omega) (by clear * - hs2783; omega)
    have A2786 := loc2t (s 3 + q)
    have w2787 := Wc (s 3) (s 3 + q) (by ring)
    have w2788 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m3 m4 m5 m6 m7 hlast j0 j1 j2 j4 j5 j6 j7 k2 p1 p2 p3 p4 p5 p6 p7 p0 g1 g4 g5 g6 g7 w2782 hs2783 l2785 w2787 w2788 A2786; rcases A2786 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2789 := L7 (0) (s 1 + q) (by clear * - hs2783; omega) (by clear * - hs2783; omega)
    have l2790 := L7 (0) (s 1 + q - 1) (by clear * - hs2783; omega) (by clear * - hs2783; omega)
    have A2791 := loc2t (s 3 + q)
    have w2792 := Wc (s 3) (s 3 + q) (by ring)
    have w2793 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j4 j5 j6 j7 p1 p4 p5 p6 p7 g1 g4 g5 g6 g7 w2781 hs2783 l2789 w2792 A2791; rcases A2791 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2794 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2795 := loc2t (s 3 + q)
  have w2796 := Wc (s 3) (s 3 + q) (by ring)
  have w2797 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs2798 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) ∨ ((s 0 + 1 * K) < s 3 + q ∧ s 3 + q < (s 1 + 1 * K)) ∨ s 3 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j3 j4 j5 j6 k4 p3 p4 p5 p6 p0 g3 g4 g5 g6 w2796 w2797 A2795; rcases A2795 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2795
  rcases hs2798 with hs2798 | hs2798 | hs2798 | hs2798 | hs2798 | hs2798
  ·
    have l2799 := L4 (0) (s 3 + q) (by clear * - hs2798; omega) (by clear * - hs2798; omega)
    have l2800 := L4 (0) (s 3 + q - 1) (by clear * - hs2798; omega) (by clear * - hs2798; omega)
    have A2801 := loc2u (s 7 - q)
    have w2802 := Wc (s 7 - q) (s 7) (by ring)
    have w2803 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
    have hs2804 : ((s 5 + 0 * K) < s 7 - q ∧ s 7 - q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 hlast j3 j5 j6 j7 p5 p6 p7 g3 g5 g6 g7 w2797 hs2798 l2800 w2802 w2803 A2801; rcases A2801 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2801
    have l2805 := L5 (0) (s 7 - q) (by clear * - hs2804; omega) (by clear * - hs2804; omega)
    have l2806 := L5 (0) (s 7 - q - 1) (by clear * - hs2804; omega) (by clear * - hs2804; omega)
    have A2807 := loc2t (s 0 + q)
    have w2808 := Wc (s 0) (s 0 + q) (by ring)
    have w2809 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m7 hlast j0 j3 j5 p5 p0 g0 g3 g5 w2797 hs2798 l2800 w2802 hs2804 l2805 w2808 A2807; rcases A2807 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2810 := L7 (0) (s 3 + q) (by clear * - hs2798; omega) (by clear * - m7 hlast hs2798; omega)
    have l2811 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs2798; omega) (by clear * - hs2798; omega)
    have A2812 := loc2t (s 7 + q)
    have w2813 := Wc (s 7) (s 7 + q) (by ring)
    have w2814 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs2815 : s 7 + q = (s 1 + 1 * K) := by clear * - hq1 hq2 m0 m1 m2 m7 hlast j4 j5 j6 p3 p4 p5 p6 p7 g4 g5 g6 w2796 w2797 hs2798 l2810 l2811 w2813 w2814 A2812; rcases A2812 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2812
    have l2816 := L1 (1) (s 7 + q) (by clear * - hs2815; omega) (by clear * - m1 hs2815; omega)
    have l2817 := L0 (1) (s 7 + q - 1) (by clear * - m0 hs2815; omega) (by clear * - hs2815; omega)
    have A2818 := loc2t (s 1 + q)
    have w2819 := Wc (s 1) (s 1 + q) (by ring)
    have w2820 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2821 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq2 m0 m1 m2 m3 m7 hlast j4 j5 j6 p1 p4 p5 p6 p7 g4 g5 g6 w2796 hs2798 l2810 w2813 w2814 hs2815 l2816 l2817 w2819 w2820 A2818; rcases A2818 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2818
    have l2822 := L5 (0) (s 1 + q) (by clear * - hs2821; omega) (by clear * - hs2821; omega)
    have l2823 := L5 (0) (s 1 + q - 1) (by clear * - hs2821; omega) (by clear * - hs2821; omega)
    have A2824 := loc2t (s 4 + q)
    have w2825 := Wc (s 4) (s 4 + q) (by ring)
    have w2826 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2827 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m1 m2 m3 m4 m6 m7 hlast j5 j6 p5 p6 p7 g5 g6 hs2798 w2814 hs2815 l2817 hs2821 w2825 A2824; rcases A2824 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2824
    have l2828 := L7 (0) (s 4 + q) (by clear * - hs2827; omega) (by clear * - hs2827; omega)
    have l2829 := L7 (0) (s 4 + q - 1) (by clear * - hs2827; omega) (by clear * - hs2827; omega)
    have A2830 := loc2t (s 5 + q)
    have w2831 := Wc (s 5) (s 5 + q) (by ring)
    have w2832 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs2833 : s 5 + q = (s 0 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m6 m7 hlast j1 j4 j5 p1 p5 g1 g4 g5 hs2798 hs2815 w2819 hs2821 l2822 w2826 l2829 w2831 w2832 A2830; rcases A2830 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2830
    have l2834 := L0 (1) (s 5 + q) (by clear * - hs2833; omega) (by clear * - m6 hs2815 hs2821; omega)
    have l2835 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs2827; omega) (by clear * - hs2833; omega)
    have A2836 := loc2t (s 0 + q)
    have w2837 := Wc (s 0) (s 0 + q) (by ring)
    have w2838 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2839 : s 0 + q = (s 2 + 0 * K) := by clear * - m3 m4 m6 j1 j4 j5 p1 p4 p5 p0 g1 g4 g5 w2796 hs2798 l2810 hs2815 w2819 hs2821 l2822 hs2833 w2837 w2838 A2836; rcases A2836 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2836
    have l2840 := L2 (0) (s 0 + q) (by clear * - hs2839; omega) (by clear * - m2 hs2839; omega)
    have l2841 := L1 (0) (s 0 + q - 1) (by clear * - m7 hlast hs2815; omega) (by clear * - hs2839; omega)
    have A2842 := loc2t (s 6 + q)
    have w2843 := Wc (s 6) (s 6 + q) (by ring)
    have w2844 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2845 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hA m2 m6 hs2798 hs2815 hs2821 hs2839; omega
    clear A2842
    have l2846 := L0 (1) (s 6 + q) (by clear * - hs2845; omega) (by clear * - hs2845; omega)
    have l2847 := L0 (1) (s 6 + q - 1) (by clear * - hs2845; omega) (by clear * - hs2845; omega)
    have A2848 := loc2u (s 0 - q)
    have w2849 := Wc (s 0 - q) (s 0) (by ring)
    have w2850 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs2851 : s 0 - q = (s 5 - 1 * K) := by clear * - hs2833; omega
    clear A2848
    have l2852 := L5 (-1) (s 0 - q) (by clear * - hs2833; omega) (by clear * - hs2845; omega)
    have l2853 := L4 (-1) (s 0 - q - 1) (by clear * - hs2827; omega) (by clear * - hs2833; omega)
    have A2854 := loc2u (s 1 - q)
    have w2855 := Wc (s 1 - q) (s 1) (by ring)
    have w2856 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2857 : s 1 - q = (s 7 - 1 * K) := by clear * - hs2815; omega
    clear A2854
    have l2858 := L7 (-1) (s 1 - q) (by clear * - hs2815; omega) (by clear * - m7 hlast hs2815; omega)
    have l2859 := L6 (-1) (s 1 - q - 1) (by clear * - hs2845; omega) (by clear * - hs2815; omega)
    have A2860 := loc2u (s 2 - q)
    have w2861 := Wc (s 2 - q) (s 2) (by ring)
    have w2862 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2863 : s 2 - q = (s 0 + 0 * K) := by clear * - hs2839; omega
    clear A2860
    have l2864 := L0 (0) (s 2 - q) (by clear * - hs2839; omega) (by clear * - m2 m3 m4 hs2821; omega)
    have l2865 := L7 (-1) (s 2 - q - 1) (by clear * - m1 hs2815; omega) (by clear * - hs2839; omega)
    have A2866 := loc2u (s 3 - q)
    have w2867 := Wc (s 3 - q) (s 3) (by ring)
    have w2868 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (clear * - m1 m2 m3 m4 m6 j1 j4 j5 p1 p4 p5 g1 g4 g5 w2819 hs2821 l2822 hs2827 hs2839 w2867 A2866; rcases A2866 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2869 := L7 (0) (s 3 + q) (by clear * - hs2798; omega) (by clear * - hs2798; omega)
    have l2870 := L7 (0) (s 3 + q - 1) (by clear * - hs2798; omega) (by clear * - hs2798; omega)
    have A2871 := loc2t (s 6 + q)
    have w2872 := Wc (s 6) (s 6 + q) (by ring)
    have w2873 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs2874 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j2 j4 j5 j6 p2 p3 p4 p5 p6 g2 g4 g5 g6 w2796 w2797 hs2798 l2869 l2870 w2872 w2873 A2871; rcases A2871 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2871
    have l2875 := L0 (1) (s 6 + q) (by clear * - hs2874; omega) (by clear * - hs2874; omega)
    have l2876 := L0 (1) (s 6 + q - 1) (by clear * - hs2874; omega) (by clear * - hs2874; omega)
    have A2877 := loc2t (s 0 + q)
    have w2878 := Wc (s 0) (s 0 + q) (by ring)
    have w2879 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2880 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m1 m3 m6 j4 j5 j6 p3 p4 p5 p6 p0 g4 g5 g6 w2796 w2797 hs2798 l2869 l2870 w2872 hs2874 l2875 w2878 w2879 A2877; rcases A2877 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2877
    have l2881 := L5 (0) (s 0 + q) (by clear * - hs2880; omega) (by clear * - hq1 hs2874; omega)
    have l2882 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs2880; omega) (by clear * - hs2880; omega)
    have A2883 := loc2t (s 1 + q)
    have w2884 := Wc (s 1) (s 1 + q) (by ring)
    have w2885 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2886 : s 1 + q = (s 7 + 0 * K) := by clear * - hq2 m1 m2 j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 g2 g4 g5 g6 w2796 w2797 hs2798 l2869 l2870 w2872 hs2874 l2875 w2884 w2885 A2883; rcases A2883 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2883
    have l2887 := L7 (0) (s 1 + q) (by clear * - hs2886; omega) (by clear * - m1 m2 hs2798; omega)
    have l2888 := L6 (0) (s 1 + q - 1) (by clear * - m6 hs2886; omega) (by clear * - hs2886; omega)
    have A2889 := loc2t (s 2 + q)
    have w2890 := Wc (s 2) (s 2 + q) (by ring)
    have w2891 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2892 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 hs2880 hs2886; omega
    clear A2889
    have l2893 := L7 (0) (s 2 + q) (by clear * - hs2892; omega) (by clear * - hs2892; omega)
    have l2894 := L7 (0) (s 2 + q - 1) (by clear * - hs2892; omega) (by clear * - hs2892; omega)
    have A2895 := loc2t (s 4 + q)
    have w2896 := Wc (s 4) (s 4 + q) (by ring)
    have w2897 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2898 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 hs2880 hs2892; omega
    clear A2895
    have l2899 := L7 (0) (s 4 + q) (by clear * - hs2898; omega) (by clear * - hs2898; omega)
    have l2900 := L7 (0) (s 4 + q - 1) (by clear * - hs2898; omega) (by clear * - hs2898; omega)
    have A2901 := loc2t (s 5 + q)
    have w2902 := Wc (s 5) (s 5 + q) (by ring)
    have w2903 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m6 j4 j5 p4 p5 g4 g5 w2796 l2869 hs2874 hs2880 hs2892 w2902 A2901; rcases A2901 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2904 := L0 (1) (s 3 + q) (by clear * - hs2798; omega) (by clear * - hs2798; omega)
    have l2905 := L0 (1) (s 3 + q - 1) (by clear * - hs2798; omega) (by clear * - hs2798; omega)
    have A2906 := loc2t (s 0 + q)
    have w2907 := Wc (s 0) (s 0 + q) (by ring)
    have w2908 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs2909 : s 0 + q = (s 2 + 0 * K) := by clear * - hq1 m3 m4 m5 m6 m7 hlast j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w2796 hs2798 l2904 w2907 w2908 A2906; rcases A2906 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2906
    have l2910 := L2 (0) (s 0 + q) (by clear * - hs2909; omega) (by clear * - hq1 hs2798; omega)
    have l2911 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs2909; omega) (by clear * - hs2909; omega)
    have A2912 := loc2t (s 2 + q)
    have w2913 := Wc (s 2) (s 2 + q) (by ring)
    have w2914 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2915 : s 2 + q = (s 4 + 0 * K) := by clear * - hq1 m3 m4 m5 m6 m7 hlast j1 j3 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g3 g4 g5 g6 w2796 hs2798 l2904 hs2909 w2913 w2914 A2912; rcases A2912 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2912
    have l2916 := L4 (0) (s 2 + q) (by clear * - hs2915; omega) (by clear * - m4 hs2915; omega)
    have l2917 := L3 (0) (s 2 + q - 1) (by clear * - m3 hs2915; omega) (by clear * - hs2915; omega)
    have A2918 := loc2t (s 4 + q)
    have w2919 := Wc (s 4) (s 4 + q) (by ring)
    have w2920 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs2921 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hq1 m3 m4 m5 m6 m7 hlast j1 j3 p1 p3 g1 g3 w2796 hs2798 l2904 hs2909 w2913 l2916 w2919 A2918; rcases A2918 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2918
    have l2922 := L0 (1) (s 4 + q) (by clear * - hs2921; omega) (by clear * - hs2921; omega)
    have l2923 := L0 (1) (s 4 + q - 1) (by clear * - hs2921; omega) (by clear * - hs2921; omega)
    have A2924 := loc2t (s 5 + q)
    have w2925 := Wc (s 5) (s 5 + q) (by ring)
    have w2926 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m3 m4 m5 m6 m7 hlast j1 j3 j5 p1 p3 p5 g1 g3 g5 w2796 hs2798 l2904 hs2909 w2913 hs2915 l2916 w2925 A2924; rcases A2924 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2927 := L1 (1) (s 3 + q) (by clear * - hs2798; omega) (by clear * - m1 hs2798; omega)
    have l2928 := L0 (1) (s 3 + q - 1) (by clear * - m0 hs2798; omega) (by clear * - hs2798; omega)
    have A2929 := loc2t (s 1 + q)
    have w2930 := Wc (s 1) (s 1 + q) (by ring)
    have w2931 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2932 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j1 g1 hs2798 w2931 A2929; rcases A2929 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2929
    have l2933 := L2 (0) (s 1 + q) (by clear * - hs2932; omega) (by clear * - hs2932; omega)
    have l2934 := L2 (0) (s 1 + q - 1) (by clear * - hs2932; omega) (by clear * - hs2932; omega)
    have A2935 := loc2t (s 6 + q)
    have w2936 := Wc (s 6) (s 6 + q) (by ring)
    have w2937 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - m0 m3 m4 m5 m6 m7 hlast j4 j5 j6 p4 p5 p6 g4 g5 g6 w2796 hs2798 l2927 w2930 hs2932 l2933 w2936 A2935; rcases A2935 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2938 := L1 (1) (s 3 + q) (by clear * - hs2798; omega) (by clear * - hs2798; omega)
    have l2939 := L1 (1) (s 3 + q - 1) (by clear * - hs2798; omega) (by clear * - hs2798; omega)
    have A2940 := loc2t (s 1 + q)
    have w2941 := Wc (s 1) (s 1 + q) (by ring)
    have w2942 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2943 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j1 g1 hs2798 w2942 A2940; rcases A2940 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2940
    have l2944 := L2 (0) (s 1 + q) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have l2945 := L2 (0) (s 1 + q - 1) (by clear * - hs2943; omega) (by clear * - hs2943; omega)
    have A2946 := loc2t (s 6 + q)
    have w2947 := Wc (s 6) (s 6 + q) (by ring)
    have w2948 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 hlast j4 j5 j6 p3 p4 p5 p6 g4 g5 g6 w2796 w2797 hs2798 l2938 l2939 w2947 A2946; rcases A2946 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub2949 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A2950 := loc2t (s 6 + q)
  have w2951 := Wc (s 6) (s 6 + q) (by ring)
  have w2952 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs2953 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) ∨ s 6 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) ∨ ((s 2 + 1 * K) < s 6 + q ∧ s 6 + q < (s 3 + 1 * K)) ∨ s 6 + q = (s 3 + 1 * K) ∨ ((s 4 + 1 * K) < s 6 + q ∧ s 6 + q < (s 5 + 1 * K)) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 m5 m6 m7 hlast j0 j2 j4 j5 j6 j7 p2 p4 p5 p6 p7 p0 g0 g2 g4 g5 g6 g7 w2951 w2952 A2950; rcases A2950 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A2950
  rcases hs2953 with hs2953 | hs2953 | hs2953 | hs2953 | hs2953 | hs2953
  ·
    have l2954 := L7 (0) (s 6 + q) (by clear * - hs2953; omega) (by clear * - hs2953; omega)
    have l2955 := L7 (0) (s 6 + q - 1) (by clear * - hs2953; omega) (by clear * - hs2953; omega)
    have A2956 := loc2u (s 1 - q)
    have w2957 := Wc (s 1 - q) (s 1) (by ring)
    have w2958 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2959 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 0 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j0 j1 j7 p1 p7 p0 g0 g1 g7 hs2953 w2957 w2958 A2956; rcases A2956 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2956
    have l2960 := L7 (-1) (s 1 - q) (by clear * - hs2959; omega) (by clear * - hs2959; omega)
    have l2961 := L7 (-1) (s 1 - q - 1) (by clear * - hs2959; omega) (by clear * - hs2959; omega)
    have A2962 := loc2t (s 3 + q)
    have w2963 := Wc (s 3) (s 3 + q) (by ring)
    have w2964 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs2965 : s 3 + q = (s 6 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m5 j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w2952 hs2953 l2955 w2957 l2960 w2963 w2964 A2962; rcases A2962 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2962
    have l2966 := L6 (0) (s 3 + q) (by clear * - hs2965; omega) (by clear * - m6 hs2965; omega)
    have l2967 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs2965; omega) (by clear * - hs2965; omega)
    have A2968 := loc2t (s 1 + q)
    have w2969 := Wc (s 1) (s 1 + q) (by ring)
    have w2970 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs2971 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m6 j0 j4 j5 p1 p4 p5 p6 p0 g0 g4 g5 w2952 hs2953 l2955 hs2965 w2970 A2968; rcases A2968 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2968
    have l2972 := L5 (0) (s 1 + q) (by clear * - hs2971; omega) (by clear * - hs2971; omega)
    have l2973 := L5 (0) (s 1 + q - 1) (by clear * - hs2971; omega) (by clear * - hs2971; omega)
    have A2974 := loc2t (s 2 + q)
    have w2975 := Wc (s 2) (s 2 + q) (by ring)
    have w2976 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs2977 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m1 m2 hs2965 hs2971; omega
    clear A2974
    have l2978 := L5 (0) (s 2 + q) (by clear * - hs2977; omega) (by clear * - hs2977; omega)
    have l2979 := L5 (0) (s 2 + q - 1) (by clear * - hs2977; omega) (by clear * - hs2977; omega)
    have A2980 := loc2u (s 2 - q)
    have w2981 := Wc (s 2 - q) (s 2) (by ring)
    have w2982 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs2983 : ((s 7 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - hA m0 m1 hs2953 hs2959 hs2977; omega
    clear A2980
    have l2984 := L7 (-1) (s 2 - q) (by clear * - hs2983; omega) (by clear * - hs2983; omega)
    have l2985 := L7 (-1) (s 2 - q - 1) (by clear * - hs2983; omega) (by clear * - hs2983; omega)
    have A2986 := loc2u (s 3 - q)
    have w2987 := Wc (s 3 - q) (s 3) (by ring)
    have w2988 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (clear * - hA m0 j2 j4 j5 p2 p3 p4 p5 p6 g2 g4 g5 w2952 hs2953 l2955 w2957 l2960 hs2965 hs2971 w2987 w2988 A2986; rcases A2986 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l2989 := L1 (1) (s 6 + q) (by clear * - hs2953; omega) (by clear * - m1 hs2953; omega)
    have l2990 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs2953; omega) (by clear * - hs2953; omega)
    have A2991 := loc2u (s 1 - q)
    have w2992 := Wc (s 1 - q) (s 1) (by ring)
    have w2993 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs2994 : s 1 - q = (s 6 - 1 * K) := by clear * - hs2953; omega
    clear A2991
    have l2995 := L6 (-1) (s 1 - q) (by clear * - hs2994; omega) (by clear * - m6 hs2953; omega)
    have l2996 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs2994; omega) (by clear * - hs2953; omega)
    have A2997 := loc2t (s 1 + q)
    have w2998 := Wc (s 1) (s 1 + q) (by ring)
    have w2999 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3000 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m6 m7 hlast j0 j1 j2 j3 j5 j7 k2 p1 p2 p3 p5 p7 p0 g1 g3 g5 g7 w2951 hs2953 l2989 w2998 w2999 A2997; rcases A2997 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A2997
    rcases hs3000 with hs3000 | hs3000 | hs3000 | hs3000
    ·
      have l3001 := L2 (0) (s 1 + q) (by clear * - hs3000; omega) (by clear * - hs3000; omega)
      have l3002 := L2 (0) (s 1 + q - 1) (by clear * - hs3000; omega) (by clear * - hs3000; omega)
      have A3003 := loc2t (s 3 + q)
      have w3004 := Wc (s 3) (s 3 + q) (by ring)
      have w3005 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3006 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 hlast j0 j3 j7 p1 p3 p7 p0 g0 g3 g7 w2951 l2989 hs2994 w2998 w2999 hs3000 l3001 l3002 w3004 w3005 A3003; rcases A3003 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3003
      have l3007 := L7 (0) (s 3 + q) (by clear * - hs3006; omega) (by clear * - hs3006; omega)
      have l3008 := L7 (0) (s 3 + q - 1) (by clear * - hs3006; omega) (by clear * - hs3006; omega)
      have e0 : v 0 = -1 := by clear * - j0 p1 p3 p0 g0 w2999 l3002 w3005 l3008; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2998 w2999 l3001 l3002; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p1 p3 p0 g2 w2999 l3002 w3005 l3008; omega
      have e3 : v 3 = 1 := by clear * - j3 g3 w3004 w3005 l3007 l3008; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p1 p3 p0 g4 w2999 l3002 w3005 l3008; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p1 p3 p0 g5 w2999 l3002 w3005 l3008; omega
      have e6 : v 6 = 2 := by clear * - j4 j5 j6 j7 p1 p4 p5 p6 p7 g4 g5 g7 w2951 w2952 l2989 l2990 w2998 w2999 l3001 l3002 w3004 l3007; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p1 p3 p0 g7 w2999 l3002 w3005 l3008; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T6
    ·
      have l3009 := L3 (0) (s 1 + q) (by clear * - hs3000; omega) (by clear * - m3 hs3000; omega)
      have l3010 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs3000; omega) (by clear * - hs3000; omega)
      have A3011 := loc2t (s 0 + q)
      have w3012 := Wc (s 0) (s 0 + q) (by ring)
      have w3013 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
      have hs3014 : s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - m0 m3 m4 m5 m6 m7 hlast j1 p1 g1 hs2953 hs3000 w3012 A3011; rcases A3011 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3011
      rcases hs3014 with hs3014 | hs3014
      ·
        have l3015 := L2 (0) (s 0 + q) (by clear * - hs3014; omega) (by clear * - m0 hs3000; omega)
        have l3016 := L1 (0) (s 0 + q - 1) (by clear * - m6 m7 hlast hs2953; omega) (by clear * - hs3014; omega)
        have A3017 := loc2t (s 3 + q)
        have w3018 := Wc (s 3) (s 3 + q) (by ring)
        have w3019 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
        have hs3020 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq2 m0 m1 m3 m4 m5 m6 j0 j2 j3 j7 k2 p1 p2 p3 p7 p0 g0 g3 g7 w2951 hs2953 l2989 w2999 hs3000 l3010 hs3014 w3018 w3019 A3017; rcases A3017 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A3017
        have l3021 := L7 (0) (s 3 + q) (by clear * - hs3020; omega) (by clear * - hs3020; omega)
        have l3022 := L7 (0) (s 3 + q - 1) (by clear * - hs3020; omega) (by clear * - hs3020; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 p3 p0 g0 w2999 l3010 w3019 l3022; omega
        have e1 : v 1 = 1 := by clear * - j1 p3 p0 g1 w2999 l3010 w3013 l3016 w3019 l3022; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 p3 p0 g2 w2999 l3010 w3019 l3022; omega
        have e3 : v 3 = 1 := by clear * - j3 p0 g3 w2998 l3009 w3013 l3016 w3019 l3022; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p1 p3 p0 g4 w2999 l3010 w3019 l3022; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 p3 p0 g5 w2999 l3010 w3019 l3022; omega
        have e6 : v 6 = 2 := by clear * - j4 j5 j6 j7 p1 p3 p4 p5 p6 p7 p0 g4 g5 g7 w2951 w2952 l2989 l2990 w2998 w2999 l3009 l3010 w3013 l3016 w3019 l3022; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 p3 p0 g7 w2999 l3010 w3019 l3022; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T6
      ·
        have l3023 := L2 (0) (s 0 + q) (by clear * - hs3014; omega) (by clear * - hs3014; omega)
        have l3024 := L2 (0) (s 0 + q - 1) (by clear * - hs3014; omega) (by clear * - hs3014; omega)
        have e0 : v 0 = -1 := by clear * - j0 p1 g0 w2999 l3010 w3013 l3024; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w2999 l3010 w3013 l3024; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p1 g2 w2999 l3010 w3013 l3024; omega
        have e3 : v 3 = 1 := by clear * - j0 j2 j3 k2 p1 p2 p3 g3 w2998 w2999 l3009 l3010 w3013 l3024; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p1 g4 w2999 l3010 w3013 l3024; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p1 g5 w2999 l3010 w3013 l3024; omega
        have e6 : v 6 = 2 := by clear * - j0 j2 j4 j5 j6 j7 k2 p1 p2 p4 p5 p6 p7 p0 g4 g5 g7 w2951 w2952 l2989 l2990 w2998 w2999 l3009 l3010 w3013 l3024; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p1 g7 w2999 l3010 w3013 l3024; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T6
    ·
      have l3025 := L4 (0) (s 1 + q) (by clear * - hs3000; omega) (by clear * - hs3000; omega)
      have l3026 := L4 (0) (s 1 + q - 1) (by clear * - hs3000; omega) (by clear * - hs3000; omega)
      have e0 : v 0 = -1 := by clear * - j0 j7 p1 p7 p0 g0 g7 w2951 l2989 w2998 w2999 l3025 l3026; omega
      have e1 : v 1 = 1 := by clear * - j1 g1 w2998 w2999 l3025 l3026; omega
      have e2 : v 2 = -1 := by clear * - j0 j7 k2 p1 p7 p0 g2 g7 w2951 l2989 w2998 w2999 l3025 l3026; omega
      have e3 : v 3 = 1 := by clear * - j0 j2 j3 j4 j7 k2 k4 p1 p2 p3 p4 p7 p0 g3 g7 w2951 l2989 w2998 w2999 l3025 l3026; omega
      have e4 : v 4 = -1 := by clear * - j0 j7 k4 p1 p7 p0 g4 g7 w2951 l2989 w2998 w2999 l3025 l3026; omega
      have e5 : v 5 = -1 := by clear * - j5 p1 p5 p6 g5 w2952 l2990 w2999 l3026; omega
      have e6 : v 6 = 2 := by clear * - j0 j5 j6 j7 p1 p5 p6 p7 p0 g0 g5 g7 w2951 w2952 l2989 l2990 w2998 w2999 l3025 l3026; omega
      have e7 : v 7 = -1 := by clear * - j0 j7 k7 p1 p7 p0 g7 w2951 l2989 w2998 w2999 l3025 l3026; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T6
    ·
      have l3027 := L5 (0) (s 1 + q) (by clear * - hs3000; omega) (by clear * - hs3000; omega)
      have l3028 := L5 (0) (s 1 + q - 1) (by clear * - hs3000; omega) (by clear * - hs3000; omega)
      have A3029 := loc2t (s 3 + q)
      have w3030 := Wc (s 3) (s 3 + q) (by ring)
      have w3031 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3032 : s 3 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m6 m7 hlast j1 j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g4 g5 g6 w2998 hs3000 l3027 w3030 w3031 A3029; rcases A3029 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3029
      have l3033 := L6 (0) (s 3 + q) (by clear * - hs3032; omega) (by clear * - m6 hs3032; omega)
      have l3034 := L5 (0) (s 3 + q - 1) (by clear * - m1 m2 hs3000; omega) (by clear * - hs3032; omega)
      have A3035 := loc2t (s 2 + q)
      have w3036 := Wc (s 2) (s 2 + q) (by ring)
      have w3037 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3038 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m1 m2 hs3000 hs3032; omega
      clear A3035
      have l3039 := L5 (0) (s 2 + q) (by clear * - hs3038; omega) (by clear * - hs3038; omega)
      have l3040 := L5 (0) (s 2 + q - 1) (by clear * - hs3038; omega) (by clear * - hs3038; omega)
      have A3041 := loc2u (s 3 - q)
      have w3042 := Wc (s 3 - q) (s 3) (by ring)
      have w3043 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - m0 m6 m7 hlast j1 j2 j4 j5 p1 p2 p3 p4 p5 g1 g2 g4 g5 hs2953 w2998 hs3000 l3027 w3030 hs3032 l3033 w3042 w3043 A3041; rcases A3041 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3044 := L1 (1) (s 6 + q) (by clear * - hs2953; omega) (by clear * - hs2953; omega)
    have l3045 := L1 (1) (s 6 + q - 1) (by clear * - hs2953; omega) (by clear * - hs2953; omega)
    have A3046 := loc2t (s 3 + q)
    have w3047 := Wc (s 3) (s 3 + q) (by ring)
    have w3048 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3049 : s 3 + q = (s 6 + 0 * K) := by clear * - m0 m2 m3 m4 m5 m6 m7 hlast j1 j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g4 g5 g6 w2952 hs2953 l3045 w3047 w3048 A3046; rcases A3046 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3046
    have l3050 := L6 (0) (s 3 + q) (by clear * - hs3049; omega) (by clear * - m6 hs3049; omega)
    have l3051 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs3049; omega) (by clear * - hs3049; omega)
    have A3052 := loc2u (s 1 - q)
    have w3053 := Wc (s 1 - q) (s 1) (by ring)
    have w3054 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3055 : ((s 5 - 1 * K) < s 1 - q ∧ s 1 - q < (s 6 - 1 * K)) := by clear * - hq1 m0 m3 m6 m7 hlast j1 j4 j5 p4 p5 p6 g1 g4 g5 w2952 hs2953 l3045 hs3049 w3054 A3052; rcases A3052 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3052
    have l3056 := L5 (-1) (s 1 - q) (by clear * - hs3055; omega) (by clear * - hs2953; omega)
    have l3057 := L5 (-1) (s 1 - q - 1) (by clear * - hs3055; omega) (by clear * - hs2953; omega)
    have A3058 := loc2u (s 3 - q)
    have w3059 := Wc (s 3 - q) (s 3) (by ring)
    have w3060 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (clear * - m0 m2 m3 m4 m6 m7 hlast j1 j2 j4 j5 j6 p1 p2 p3 p4 p5 p6 g1 g2 g4 g5 g6 w2952 hs2953 l3045 hs3055 w3059 w3060 A3058; rcases A3058 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3061 := L2 (1) (s 6 + q) (by clear * - hs2953; omega) (by clear * - hs2953; omega)
    have l3062 := L2 (1) (s 6 + q - 1) (by clear * - hs2953; omega) (by clear * - hs2953; omega)
    have A3063 := loc2t (s 1 + q)
    have w3064 := Wc (s 1) (s 1 + q) (by ring)
    have w3065 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m6 m7 hlast j0 j2 j3 j6 j7 p1 p2 p3 p6 p7 p0 g0 g2 g3 g6 g7 w2951 hs2953 l3061 w3064 w3065 A3063; rcases A3063 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3066 := L3 (1) (s 6 + q) (by clear * - hs2953; omega) (by clear * - m3 hs2953; omega)
    have l3067 := L2 (1) (s 6 + q - 1) (by clear * - m2 hs2953; omega) (by clear * - hs2953; omega)
    have A3068 := loc2t (s 3 + q)
    have w3069 := Wc (s 3) (s 3 + q) (by ring)
    have w3070 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3071 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m6 m7 hlast j3 j4 j5 p4 p5 g3 g4 g5 hs2953 w3069 w3070 A3068; rcases A3068 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3068
    have l3072 := L4 (0) (s 3 + q) (by clear * - hs3071; omega) (by clear * - hs3071; omega)
    have l3073 := L4 (0) (s 3 + q - 1) (by clear * - hs3071; omega) (by clear * - hs3071; omega)
    have A3074 := loc2t (s 0 + q)
    have w3075 := Wc (s 0) (s 0 + q) (by ring)
    have w3076 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs3077 : s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m5 m6 m7 hlast j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p0 g1 g3 g7 w2951 hs2953 l3066 hs3071 w3075 A3074; rcases A3074 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3074
    rcases hs3077 with hs3077 | hs3077
    ·
      have l3078 := L4 (0) (s 0 + q) (by clear * - hs3077; omega) (by clear * - m0 m1 m2 hs3071; omega)
      have l3079 := L3 (0) (s 0 + q - 1) (by clear * - m6 m7 hlast hs2953; omega) (by clear * - hs3077; omega)
      have e0 : v 0 = -1 := by clear * - j0 j7 p7 p0 g0 g7 w2951 l3066 w3069 l3072 w3075 l3078; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j7 k2 p1 p2 p3 p7 p0 g1 g3 g7 w2951 l3066 w3069 l3072 w3075 l3078; omega
      have e2 : v 2 = -1 := by clear * - j0 j7 k2 p7 p0 g2 g7 w2951 l3066 w3069 l3072 w3075 l3078; omega
      have e3 : v 3 = 1 := by clear * - j3 g3 w3069 w3070 l3072 l3073; omega
      have e4 : v 4 = -1 := by clear * - j4 p4 g4 w3069 l3072; omega
      have e5 : v 5 = -1 := by clear * - j5 p3 p5 p6 g5 w2952 l3067 w3070 l3073; omega
      have e6 : v 6 = 2 := by clear * - j0 j5 j6 j7 p3 p5 p6 p7 p0 g0 g5 g7 w2951 w2952 l3066 l3067 w3069 w3070 l3072 l3073 w3075 l3078; omega
      have e7 : v 7 = -1 := by clear * - j0 j7 k7 p7 p0 g7 w2951 l3066 w3069 l3072 w3075 l3078; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T6
    ·
      have l3080 := L4 (0) (s 0 + q) (by clear * - hs3077; omega) (by clear * - hs3077; omega)
      have l3081 := L4 (0) (s 0 + q - 1) (by clear * - hs3077; omega) (by clear * - hs3077; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w3075 w3076 l3080 l3081; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w3069 l3072 w3075 w3076 l3080 l3081; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w3075 w3076 l3080 l3081; omega
      have e3 : v 3 = 1 := by clear * - j3 g3 w3069 w3070 l3072 l3073; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w3075 w3076 l3080 l3081; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w3075 w3076 l3080 l3081; omega
      have e6 : v 6 = 2 := by clear * - j0 j5 j6 j7 p3 p5 p6 p7 p0 g0 g5 g7 w2951 w2952 l3066 l3067 w3069 w3070 l3072 l3073 w3075 l3080; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w3075 w3076 l3080 l3081; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact T6
  ·
    have l3082 := L4 (1) (s 6 + q) (by clear * - hs2953; omega) (by clear * - hs2953; omega)
    have l3083 := L4 (1) (s 6 + q - 1) (by clear * - hs2953; omega) (by clear * - hs2953; omega)
    have A3084 := loc2t (s 1 + q)
    have w3085 := Wc (s 1) (s 1 + q) (by ring)
    have w3086 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3087 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m6 m7 hlast j0 j7 p1 p7 p0 g0 g7 w2951 hs2953 l3082 w3086 A3084; rcases A3084 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3084
    have l3088 := L5 (0) (s 1 + q) (by clear * - hs3087; omega) (by clear * - hs3087; omega)
    have l3089 := L5 (0) (s 1 + q - 1) (by clear * - hs3087; omega) (by clear * - hs3087; omega)
    have A3090 := loc2t (s 2 + q)
    have w3091 := Wc (s 2) (s 2 + q) (by ring)
    have w3092 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3093 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hq1 m1 m2 m3 hs2953 hs3087; omega
    clear A3090
    have l3094 := L5 (0) (s 2 + q) (by clear * - hs3093; omega) (by clear * - hs3093; omega)
    have l3095 := L5 (0) (s 2 + q - 1) (by clear * - hs3093; omega) (by clear * - hs3093; omega)
    have A3096 := loc2t (s 3 + q)
    have w3097 := Wc (s 3) (s 3 + q) (by ring)
    have w3098 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m6 m7 hlast j2 j4 j5 p2 p3 p4 p5 g2 g4 g5 hs2953 w3085 l3088 w3097 w3098 A3096; rcases A3096 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub3191 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (hs3103 : s 0 + q = (s 2 + 0 * K))
    (hs3110 : s 2 - q = (s 0 + 0 * K))
    (hs3117 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)))
    (hs3124 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3101 := Wc (s 0) (s 0 + q) (by ring)
  have w3102 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3104 := L2 (0) (s 0 + q) (by clear * - hs3103; omega) (by clear * - m2 hs3103; omega)
  have l3105 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3103; omega) (by clear * - hs3103; omega)
  have w3108 := Wc (s 2 - q) (s 2) (by ring)
  have w3109 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3111 := L0 (0) (s 2 - q) (by clear * - hs3103; omega) (by clear * - m0 hs3103; omega)
  have l3112 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3103; omega) (by clear * - hs3103; omega)
  have w3115 := Wc (s 6) (s 6 + q) (by ring)
  have w3116 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3118 := L0 (1) (s 6 + q) (by clear * - hs3117; omega) (by clear * - hs3117; omega)
  have l3119 := L0 (1) (s 6 + q - 1) (by clear * - hs3117; omega) (by clear * - hs3117; omega)
  have w3122 := Wc (s 7) (s 7 + q) (by ring)
  have w3123 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3189 := L1 (1) (s 7 + q) (by clear * - hs3124; omega) (by clear * - hs3124; omega)
  have l3190 := L1 (1) (s 7 + q - 1) (by clear * - hs3124; omega) (by clear * - hs3124; omega)
  have A3192 := loc2u (s 1 - q)
  have w3193 := Wc (s 1 - q) (s 1) (by ring)
  have w3194 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs3195 : ((s 6 - 1 * K) < s 1 - q ∧ s 1 - q < (s 7 - 1 * K)) := by clear * - hs3117 hs3124; omega
  clear A3192
  have l3196 := L6 (-1) (s 1 - q) (by clear * - hs3117; omega) (by clear * - hs3124; omega)
  have l3197 := L6 (-1) (s 1 - q - 1) (by clear * - hs3117; omega) (by clear * - hs3124; omega)
  have A3198 := loc2u (s 0 - q)
  have w3199 := Wc (s 0 - q) (s 0) (by ring)
  have w3200 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs3201 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 5 - 1 * K) := by clear * - hq1 hA m2 m3 m4 j6 j7 p7 p0 g6 g7 w3101 hs3103 l3104 w3116 hs3117 l3119 w3199 w3200 A3198; rcases A3198 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3198
  rcases hs3201 with hs3201 | hs3201
  ·
    have l3202 := L4 (-1) (s 0 - q) (by clear * - hs3201; omega) (by clear * - m4 hs3201; omega)
    have l3203 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3201; omega) (by clear * - hs3201; omega)
    have A3204 := loc2t (s 4 + q)
    have w3205 := Wc (s 4) (s 4 + q) (by ring)
    have w3206 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3207 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3201; omega
    clear A3204
    have l3208 := L0 (1) (s 4 + q) (by clear * - hs3201; omega) (by clear * - m4 m5 hs3117; omega)
    have l3209 := L7 (0) (s 4 + q - 1) (by clear * - m7 hlast hs3201; omega) (by clear * - hs3201; omega)
    have A3210 := loc2t (s 5 + q)
    have w3211 := Wc (s 5) (s 5 + q) (by ring)
    have w3212 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3213 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 hs3117 hs3201; omega
    clear A3210
    have l3214 := L0 (1) (s 5 + q) (by clear * - hs3213; omega) (by clear * - hs3213; omega)
    have l3215 := L0 (1) (s 5 + q - 1) (by clear * - hs3213; omega) (by clear * - hs3213; omega)
    have A3216 := loc2u (s 4 - q)
    have w3217 := Wc (s 4 - q) (s 4) (by ring)
    have w3218 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs3219 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m5 j4 j5 p5 p6 g4 g5 hs3103 w3116 hs3117 l3119 hs3124 hs3201 w3218 A3216; rcases A3216 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3216
    have l3220 := L1 (0) (s 4 - q) (by clear * - hs3219; omega) (by clear * - hs3219; omega)
    have l3221 := L1 (0) (s 4 - q - 1) (by clear * - hs3219; omega) (by clear * - hs3219; omega)
    have A3222 := loc2t (s 2 + q)
    have w3223 := Wc (s 2) (s 2 + q) (by ring)
    have w3224 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3225 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m2 m3 m4 m5 j2 j7 p2 g2 g7 hs3103 hs3117 w3123 hs3124 l3190 hs3207 hs3219 w3223 A3222; rcases A3222 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3222
    have l3226 := L6 (0) (s 2 + q) (by clear * - hs3225; omega) (by clear * - hs3225; omega)
    have l3227 := L6 (0) (s 2 + q - 1) (by clear * - hs3225; omega) (by clear * - hs3225; omega)
    have A3228 := loc2u (s 5 - q)
    have w3229 := Wc (s 5 - q) (s 5) (by ring)
    have w3230 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (clear * - hA m2 m3 m4 m5 m6 m7 hlast j1 j5 p1 p5 g1 g5 hs3103 hs3117 w3199 hs3201 l3202 hs3219 w3229 A3228; rcases A3228 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3231 := L5 (-1) (s 0 - q) (by clear * - hs3201; omega) (by clear * - hs3117; omega)
    have l3232 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3201; omega) (by clear * - hs3201; omega)
    have A3233 := loc2t (s 2 + q)
    have w3234 := Wc (s 2) (s 2 + q) (by ring)
    have w3235 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3236 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m2 m3 m4 j6 j7 p2 p6 p7 p0 g6 g7 w3101 w3102 hs3103 l3104 l3105 w3116 hs3117 l3119 hs3124 hs3201 w3234 w3235 A3233; rcases A3233 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3233
    have l3237 := L6 (0) (s 2 + q) (by clear * - hs3236; omega) (by clear * - hs3236; omega)
    have l3238 := L6 (0) (s 2 + q - 1) (by clear * - hs3236; omega) (by clear * - hs3236; omega)
    have A3239 := loc2t (s 3 + q)
    have w3240 := Wc (s 3) (s 3 + q) (by ring)
    have w3241 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3242 : s 3 + q = (s 7 + 0 * K) := by clear * - m2 m3 m4 m5 j4 j6 j7 p3 p4 p7 p0 g4 g6 g7 w3101 hs3103 l3104 w3116 hs3117 l3119 hs3124 w3200 l3232 w3240 w3241 A3239; rcases A3239 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3239
    have l3243 := L7 (0) (s 3 + q) (by clear * - hs3242; omega) (by clear * - m3 m4 hs3201; omega)
    have l3244 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs3236; omega) (by clear * - hs3242; omega)
    have A3245 := loc2t (s 4 + q)
    have w3246 := Wc (s 4) (s 4 + q) (by ring)
    have w3247 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3248 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m3 m4 hs3201 hs3242; omega
    clear A3245
    have l3249 := L7 (0) (s 4 + q) (by clear * - hs3248; omega) (by clear * - hs3248; omega)
    have l3250 := L7 (0) (s 4 + q - 1) (by clear * - hs3248; omega) (by clear * - hs3248; omega)
    have A3251 := loc2t (s 5 + q)
    have w3252 := Wc (s 5) (s 5 + q) (by ring)
    have w3253 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3254 : s 5 + q = (s 0 + 1 * K) := by clear * - hs3201; omega
    clear A3251
    have l3255 := L0 (1) (s 5 + q) (by clear * - hs3254; omega) (by clear * - m5 hs3117; omega)
    have l3256 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs3248; omega) (by clear * - hs3201; omega)
    have A3257 := loc2u (s 3 - q)
    have w3258 := Wc (s 3 - q) (s 3) (by ring)
    have w3259 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (clear * - m2 m3 j0 j4 j7 p4 p0 g0 g4 g7 w3101 hs3103 l3104 hs3117 w3123 hs3124 l3190 w3200 hs3201 l3232 hs3248 w3258 A3257; rcases A3257 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub3120 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (hs3103 : s 0 + q = (s 2 + 0 * K))
    (hs3110 : s 2 - q = (s 0 + 0 * K))
    (hs3117 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3101 := Wc (s 0) (s 0 + q) (by ring)
  have w3102 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3104 := L2 (0) (s 0 + q) (by clear * - hs3103; omega) (by clear * - m2 hs3103; omega)
  have l3105 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3103; omega) (by clear * - hs3103; omega)
  have w3108 := Wc (s 2 - q) (s 2) (by ring)
  have w3109 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3111 := L0 (0) (s 2 - q) (by clear * - hs3103; omega) (by clear * - m0 hs3103; omega)
  have l3112 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3103; omega) (by clear * - hs3103; omega)
  have w3115 := Wc (s 6) (s 6 + q) (by ring)
  have w3116 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3118 := L0 (1) (s 6 + q) (by clear * - hs3117; omega) (by clear * - hs3117; omega)
  have l3119 := L0 (1) (s 6 + q - 1) (by clear * - hs3117; omega) (by clear * - hs3117; omega)
  have A3121 := loc2t (s 7 + q)
  have w3122 := Wc (s 7) (s 7 + q) (by ring)
  have w3123 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3124 : s 7 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 hlast j6 j7 p7 g6 g7 hs3103 w3116 l3119 w3122 w3123 A3121; rcases A3121 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3121
  rcases hs3124 with hs3124 | hs3124
  ·
    have l3125 := L1 (1) (s 7 + q) (by clear * - hs3124; omega) (by clear * - m1 hs3124; omega)
    have l3126 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs3117; omega) (by clear * - hs3124; omega)
    have A3127 := loc2u (s 1 - q)
    have w3128 := Wc (s 1 - q) (s 1) (by ring)
    have w3129 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs3130 : s 1 - q = (s 7 - 1 * K) := by clear * - hs3124; omega
    clear A3127
    have l3131 := L7 (-1) (s 1 - q) (by clear * - hs3124; omega) (by clear * - m7 hlast hs3130; omega)
    have l3132 := L6 (-1) (s 1 - q - 1) (by clear * - hs3117; omega) (by clear * - hs3130; omega)
    have A3133 := loc2u (s 0 - q)
    have w3134 := Wc (s 0 - q) (s 0) (by ring)
    have w3135 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs3136 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 5 - 1 * K) := by clear * - hq1 m1 m2 m3 m4 j6 j7 p7 p0 g6 g7 w3101 hs3103 l3104 w3116 hs3117 l3119 w3134 w3135 A3133; rcases A3133 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3133
    rcases hs3136 with hs3136 | hs3136
    ·
      have l3137 := L4 (-1) (s 0 - q) (by clear * - hs3136; omega) (by clear * - m4 hs3136; omega)
      have l3138 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3136; omega) (by clear * - hs3136; omega)
      have A3139 := loc2t (s 4 + q)
      have w3140 := Wc (s 4) (s 4 + q) (by ring)
      have w3141 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3142 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3136; omega
      clear A3139
      have l3143 := L0 (1) (s 4 + q) (by clear * - hs3142; omega) (by clear * - m4 m5 hs3117; omega)
      have l3144 := L7 (0) (s 4 + q - 1) (by clear * - m7 hlast hs3136; omega) (by clear * - hs3136; omega)
      have A3145 := loc2t (s 5 + q)
      have w3146 := Wc (s 5) (s 5 + q) (by ring)
      have w3147 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3148 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 hs3117 hs3142; omega
      clear A3145
      have l3149 := L0 (1) (s 5 + q) (by clear * - hs3148; omega) (by clear * - hs3148; omega)
      have l3150 := L0 (1) (s 5 + q - 1) (by clear * - hs3148; omega) (by clear * - hs3148; omega)
      have A3151 := loc2u (s 4 - q)
      have w3152 := Wc (s 4 - q) (s 4) (by ring)
      have w3153 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs3154 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m5 m7 hlast j4 j5 p5 p6 g4 g5 hs3103 w3116 hs3117 l3119 hs3124 hs3136 w3153 A3151; rcases A3151 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3151
      have l3155 := L1 (0) (s 4 - q) (by clear * - hs3154; omega) (by clear * - hs3154; omega)
      have l3156 := L1 (0) (s 4 - q - 1) (by clear * - hs3154; omega) (by clear * - hs3154; omega)
      have A3157 := loc2t (s 2 + q)
      have w3158 := Wc (s 2) (s 2 + q) (by ring)
      have w3159 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - hA m2 m3 m4 m5 j6 j7 p7 g6 g7 w3101 hs3103 l3104 w3116 hs3117 l3119 hs3124 hs3136 hs3154 w3158 A3157; rcases A3157 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l3160 := L5 (-1) (s 0 - q) (by clear * - hs3136; omega) (by clear * - hs3117; omega)
      have l3161 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3136; omega) (by clear * - hs3136; omega)
      have A3162 := loc2t (s 2 + q)
      have w3163 := Wc (s 2) (s 2 + q) (by ring)
      have w3164 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs3165 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m6 j6 j7 p2 p6 p7 p0 g6 g7 w3101 w3102 hs3103 l3104 l3105 w3116 hs3117 l3119 hs3136 w3163 w3164 A3162; rcases A3162 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3162
      have l3166 := L6 (0) (s 2 + q) (by clear * - hs3165; omega) (by clear * - hs3165; omega)
      have l3167 := L6 (0) (s 2 + q - 1) (by clear * - hs3165; omega) (by clear * - hs3165; omega)
      have A3168 := loc2t (s 3 + q)
      have w3169 := Wc (s 3) (s 3 + q) (by ring)
      have w3170 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs3171 : s 3 + q = (s 7 + 0 * K) := by clear * - m1 m2 m3 m4 m5 j1 j4 j7 p1 p2 p3 p4 p7 p0 g1 g4 g7 w3101 l3104 hs3130 w3135 hs3136 l3161 w3164 hs3165 l3167 w3169 w3170 A3168; rcases A3168 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A3168
      have l3172 := L7 (0) (s 3 + q) (by clear * - hs3171; omega) (by clear * - m3 m4 hs3136; omega)
      have l3173 := L6 (0) (s 3 + q - 1) (by clear * - m2 hs3165; omega) (by clear * - hs3171; omega)
      have A3174 := loc2t (s 4 + q)
      have w3175 := Wc (s 4) (s 4 + q) (by ring)
      have w3176 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs3177 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m3 m4 hs3136 hs3171; omega
      clear A3174
      have l3178 := L7 (0) (s 4 + q) (by clear * - hs3177; omega) (by clear * - hs3177; omega)
      have l3179 := L7 (0) (s 4 + q - 1) (by clear * - hs3177; omega) (by clear * - hs3177; omega)
      have A3180 := loc2t (s 5 + q)
      have w3181 := Wc (s 5) (s 5 + q) (by ring)
      have w3182 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs3183 : s 5 + q = (s 0 + 1 * K) := by clear * - hs3136; omega
      clear A3180
      have l3184 := L0 (1) (s 5 + q) (by clear * - hs3183; omega) (by clear * - m5 hs3130 hs3165; omega)
      have l3185 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs3177; omega) (by clear * - hs3136; omega)
      have A3186 := loc2u (s 3 - q)
      have w3187 := Wc (s 3 - q) (s 3) (by ring)
      have w3188 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - m1 m3 m4 m5 j0 j4 j5 j6 j7 k5 p2 p4 p5 p6 p7 p0 g4 g6 g7 hs3103 w3135 hs3136 l3161 w3164 hs3165 l3167 hs3171 w3187 A3186; rcases A3186 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3189 := L1 (1) (s 7 + q) (by clear * - hs3124; omega) (by clear * - hs3124; omega)
    have l3190 := L1 (1) (s 7 + q - 1) (by clear * - hs3124; omega) (by clear * - hs3124; omega)
    exact sub3191 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3103 hs3110 hs3117 hs3124

theorem sub3276 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (hs3103 : s 0 + q = (s 2 + 0 * K))
    (hs3110 : s 2 - q = (s 0 + 0 * K))
    (hs3117 : s 6 + q = (s 1 + 1 * K))
    (hs3266 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)))
    (hs3273 : s 1 - q = (s 6 - 1 * K))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3101 := Wc (s 0) (s 0 + q) (by ring)
  have w3102 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3104 := L2 (0) (s 0 + q) (by clear * - hs3103; omega) (by clear * - m2 hs3103; omega)
  have l3105 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3103; omega) (by clear * - hs3103; omega)
  have w3108 := Wc (s 2 - q) (s 2) (by ring)
  have w3109 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3111 := L0 (0) (s 2 - q) (by clear * - hs3103; omega) (by clear * - m0 hs3103; omega)
  have l3112 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3103; omega) (by clear * - hs3103; omega)
  have w3115 := Wc (s 6) (s 6 + q) (by ring)
  have w3116 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3260 := L1 (1) (s 6 + q) (by clear * - hs3117; omega) (by clear * - m6 m7 hlast hs3103; omega)
  have l3261 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs3117; omega) (by clear * - hs3117; omega)
  have w3264 := Wc (s 7) (s 7 + q) (by ring)
  have w3265 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3267 := L1 (1) (s 7 + q) (by clear * - hs3266; omega) (by clear * - hs3266; omega)
  have l3268 := L1 (1) (s 7 + q - 1) (by clear * - hs3266; omega) (by clear * - hs3266; omega)
  have w3271 := Wc (s 1 - q) (s 1) (by ring)
  have w3272 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l3274 := L6 (-1) (s 1 - q) (by clear * - hs3117; omega) (by clear * - hs3266; omega)
  have l3275 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs3273; omega) (by clear * - hs3117; omega)
  have A3277 := loc2u (s 0 - q)
  have w3278 := Wc (s 0 - q) (s 0) (by ring)
  have w3279 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs3280 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 5 - 1 * K) := by clear * - hq1 hA m2 m3 m4 j6 j7 p6 p7 p0 g6 g7 w3101 hs3103 l3104 w3116 l3261 w3278 w3279 A3277; rcases A3277 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3277
  rcases hs3280 with hs3280 | hs3280
  ·
    have l3281 := L4 (-1) (s 0 - q) (by clear * - hs3280; omega) (by clear * - m4 hs3280; omega)
    have l3282 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs3280; omega) (by clear * - hs3280; omega)
    have A3283 := loc2t (s 4 + q)
    have w3284 := Wc (s 4) (s 4 + q) (by ring)
    have w3285 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3286 : s 4 + q = (s 0 + 1 * K) := by clear * - hs3280; omega
    clear A3283
    have l3287 := L0 (1) (s 4 + q) (by clear * - hs3286; omega) (by clear * - m4 m5 hs3117; omega)
    have l3288 := L7 (0) (s 4 + q - 1) (by clear * - m7 hlast hs3286; omega) (by clear * - hs3286; omega)
    have A3289 := loc2t (s 5 + q)
    have w3290 := Wc (s 5) (s 5 + q) (by ring)
    have w3291 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3292 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m4 m5 hs3117 hs3286; omega
    clear A3289
    have l3293 := L0 (1) (s 5 + q) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have l3294 := L0 (1) (s 5 + q - 1) (by clear * - hs3292; omega) (by clear * - hs3292; omega)
    have A3295 := loc2u (s 4 - q)
    have w3296 := Wc (s 4 - q) (s 4) (by ring)
    have w3297 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs3298 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - hq2 m2 m3 m4 m5 m6 j4 j5 p5 p6 g4 g5 hs3103 w3116 l3261 hs3266 hs3280 w3297 A3295; rcases A3295 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3295
    have l3299 := L1 (0) (s 4 - q) (by clear * - hs3298; omega) (by clear * - hs3298; omega)
    have l3300 := L1 (0) (s 4 - q - 1) (by clear * - hs3298; omega) (by clear * - hs3298; omega)
    have A3301 := loc2t (s 2 + q)
    have w3302 := Wc (s 2) (s 2 + q) (by ring)
    have w3303 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3304 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j1 j5 j7 p1 p2 p5 p7 g1 g5 g7 w3101 hs3103 l3104 w3115 l3260 hs3273 w3278 hs3280 l3281 hs3298 w3302 w3303 A3301; rcases A3301 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3301
    have l3305 := L6 (0) (s 2 + q) (by clear * - hs3304; omega) (by clear * - hs3304; omega)
    have l3306 := L6 (0) (s 2 + q - 1) (by clear * - hs3304; omega) (by clear * - hs3304; omega)
    have A3307 := loc2u (s 5 - q)
    have w3308 := Wc (s 5 - q) (s 5) (by ring)
    have w3309 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
    exfalso; (clear * - m2 m3 m4 m5 j1 j5 j7 p1 p5 p7 g1 g5 g7 w3115 hs3117 l3260 w3278 l3281 hs3286 hs3298 hs3304 w3308 A3307; rcases A3307 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3310 := L5 (-1) (s 0 - q) (by clear * - hs3280; omega) (by clear * - m0 hs3117; omega)
    have l3311 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs3280; omega) (by clear * - hs3280; omega)
    have A3312 := loc2t (s 1 + q)
    have w3313 := Wc (s 1) (s 1 + q) (by ring)
    have w3314 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs3315 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) := by clear * - hq1 hA m2 m3 m4 m5 j1 j4 j6 j7 p4 p6 p7 p0 g1 g4 g6 g7 w3102 l3105 w3115 hs3117 l3260 hs3266 w3279 hs3280 l3311 w3313 w3314 A3312; rcases A3312 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3312
    have l3316 := L2 (0) (s 1 + q) (by clear * - hs3315; omega) (by clear * - hs3315; omega)
    have l3317 := L2 (0) (s 1 + q - 1) (by clear * - hs3315; omega) (by clear * - hs3315; omega)
    have A3318 := loc2t (s 2 + q)
    have w3319 := Wc (s 2) (s 2 + q) (by ring)
    have w3320 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs3321 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hA m3 m4 m6 j1 j7 p1 p7 g1 g7 w3101 hs3103 l3104 w3115 hs3117 l3260 hs3280 hs3315 w3319 A3318; rcases A3318 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3318
    have l3322 := L6 (0) (s 2 + q) (by clear * - hs3321; omega) (by clear * - hs3321; omega)
    have l3323 := L6 (0) (s 2 + q - 1) (by clear * - hs3321; omega) (by clear * - hs3321; omega)
    have A3324 := loc2t (s 3 + q)
    have w3325 := Wc (s 3) (s 3 + q) (by ring)
    have w3326 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs3327 : s 3 + q = (s 7 + 0 * K) := by clear * - hA m3 m4 m5 j2 j4 j7 p2 p3 p4 p7 p0 g2 g4 g7 w3115 l3260 hs3273 w3279 hs3280 l3311 hs3315 w3325 w3326 A3324; rcases A3324 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3324
    have l3328 := L7 (0) (s 3 + q) (by clear * - hs3327; omega) (by clear * - m3 m4 hs3280; omega)
    have l3329 := L6 (0) (s 3 + q - 1) (by clear * - hA m3 m4 m5 hs3117 hs3315; omega) (by clear * - hs3327; omega)
    have A3330 := loc2t (s 4 + q)
    have w3331 := Wc (s 4) (s 4 + q) (by ring)
    have w3332 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3333 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m3 m4 hs3280 hs3327; omega
    clear A3330
    have l3334 := L7 (0) (s 4 + q) (by clear * - hs3333; omega) (by clear * - hs3333; omega)
    have l3335 := L7 (0) (s 4 + q - 1) (by clear * - hs3333; omega) (by clear * - hs3333; omega)
    have A3336 := loc2t (s 5 + q)
    have w3337 := Wc (s 5) (s 5 + q) (by ring)
    have w3338 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs3339 : s 5 + q = (s 0 + 1 * K) := by clear * - hs3280; omega
    clear A3336
    have l3340 := L0 (1) (s 5 + q) (by clear * - hs3339; omega) (by clear * - m5 hs3117; omega)
    have l3341 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs3333; omega) (by clear * - hs3339; omega)
    have A3342 := loc2u (s 3 - q)
    have w3343 := Wc (s 3 - q) (s 3) (by ring)
    have w3344 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    exfalso; (clear * - hA m0 m3 j0 j4 j5 j6 j7 k5 p3 p4 p5 p6 p7 p0 g4 g6 g7 w3101 l3104 w3279 l3311 hs3315 hs3333 w3343 w3344 A3342; rcases A3342 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub3269 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (hs3103 : s 0 + q = (s 2 + 0 * K))
    (hs3110 : s 2 - q = (s 0 + 0 * K))
    (hs3117 : s 6 + q = (s 1 + 1 * K))
    (hs3266 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3101 := Wc (s 0) (s 0 + q) (by ring)
  have w3102 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3104 := L2 (0) (s 0 + q) (by clear * - hs3103; omega) (by clear * - m2 hs3103; omega)
  have l3105 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3103; omega) (by clear * - hs3103; omega)
  have w3108 := Wc (s 2 - q) (s 2) (by ring)
  have w3109 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3111 := L0 (0) (s 2 - q) (by clear * - hs3103; omega) (by clear * - m0 hs3103; omega)
  have l3112 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3103; omega) (by clear * - hs3103; omega)
  have w3115 := Wc (s 6) (s 6 + q) (by ring)
  have w3116 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3260 := L1 (1) (s 6 + q) (by clear * - hs3117; omega) (by clear * - m6 m7 hlast hs3103; omega)
  have l3261 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs3117; omega) (by clear * - hs3117; omega)
  have w3264 := Wc (s 7) (s 7 + q) (by ring)
  have w3265 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have l3267 := L1 (1) (s 7 + q) (by clear * - hs3266; omega) (by clear * - hs3266; omega)
  have l3268 := L1 (1) (s 7 + q - 1) (by clear * - hs3266; omega) (by clear * - hs3266; omega)
  have A3270 := loc2u (s 1 - q)
  have w3271 := Wc (s 1 - q) (s 1) (by ring)
  have w3272 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs3273 : s 1 - q = (s 6 - 1 * K) := by clear * - hs3117; omega
  clear A3270
  have l3274 := L6 (-1) (s 1 - q) (by clear * - hs3117; omega) (by clear * - hs3266; omega)
  have l3275 := L5 (-1) (s 1 - q - 1) (by clear * - m5 hs3273; omega) (by clear * - hs3117; omega)
  exact sub3276 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3103 hs3110 hs3117 hs3266 hs3273

theorem sub3262 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (hs3103 : s 0 + q = (s 2 + 0 * K))
    (hs3110 : s 2 - q = (s 0 + 0 * K))
    (hs3117 : s 6 + q = (s 1 + 1 * K))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3101 := Wc (s 0) (s 0 + q) (by ring)
  have w3102 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3104 := L2 (0) (s 0 + q) (by clear * - hs3103; omega) (by clear * - m2 hs3103; omega)
  have l3105 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3103; omega) (by clear * - hs3103; omega)
  have w3108 := Wc (s 2 - q) (s 2) (by ring)
  have w3109 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3111 := L0 (0) (s 2 - q) (by clear * - hs3103; omega) (by clear * - m0 hs3103; omega)
  have l3112 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3103; omega) (by clear * - hs3103; omega)
  have w3115 := Wc (s 6) (s 6 + q) (by ring)
  have w3116 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have l3260 := L1 (1) (s 6 + q) (by clear * - hs3117; omega) (by clear * - m6 m7 hlast hs3103; omega)
  have l3261 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs3117; omega) (by clear * - hs3117; omega)
  have A3263 := loc2t (s 7 + q)
  have w3264 := Wc (s 7) (s 7 + q) (by ring)
  have w3265 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs3266 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - m6 m7 hlast hs3103 hs3117; omega
  clear A3263
  have l3267 := L1 (1) (s 7 + q) (by clear * - hs3266; omega) (by clear * - hs3266; omega)
  have l3268 := L1 (1) (s 7 + q - 1) (by clear * - hs3266; omega) (by clear * - hs3266; omega)
  exact sub3269 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3103 hs3110 hs3117 hs3266

theorem sub3113 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (hs3103 : s 0 + q = (s 2 + 0 * K))
    (hs3110 : s 2 - q = (s 0 + 0 * K))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3101 := Wc (s 0) (s 0 + q) (by ring)
  have w3102 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3104 := L2 (0) (s 0 + q) (by clear * - hs3103; omega) (by clear * - m2 hs3103; omega)
  have l3105 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3103; omega) (by clear * - hs3103; omega)
  have w3108 := Wc (s 2 - q) (s 2) (by ring)
  have w3109 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l3111 := L0 (0) (s 2 - q) (by clear * - hs3103; omega) (by clear * - m0 hs3103; omega)
  have l3112 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3103; omega) (by clear * - hs3103; omega)
  have A3114 := loc2t (s 6 + q)
  have w3115 := Wc (s 6) (s 6 + q) (by ring)
  have w3116 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs3117 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) ∨ s 6 + q = (s 1 + 1 * K) := by clear * - hq2 m1 m2 m3 m4 m5 m6 m7 hlast j6 j7 p7 p0 g6 g7 w3102 hs3103 l3105 w3116 A3114; rcases A3114 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3114
  rcases hs3117 with hs3117 | hs3117
  ·
    have l3118 := L0 (1) (s 6 + q) (by clear * - hs3117; omega) (by clear * - hs3117; omega)
    have l3119 := L0 (1) (s 6 + q - 1) (by clear * - hs3117; omega) (by clear * - hs3117; omega)
    exact sub3120 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3103 hs3110 hs3117
  ·
    have l3260 := L1 (1) (s 6 + q) (by clear * - hs3117; omega) (by clear * - m6 m7 hlast hs3103; omega)
    have l3261 := L0 (1) (s 6 + q - 1) (by clear * - m0 hs3117; omega) (by clear * - hs3117; omega)
    exact sub3262 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3103 hs3110 hs3117

theorem sub3106 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (hs3103 : s 0 + q = (s 2 + 0 * K))
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have w3101 := Wc (s 0) (s 0 + q) (by ring)
  have w3102 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l3104 := L2 (0) (s 0 + q) (by clear * - hs3103; omega) (by clear * - m2 hs3103; omega)
  have l3105 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3103; omega) (by clear * - hs3103; omega)
  have A3107 := loc2u (s 2 - q)
  have w3108 := Wc (s 2 - q) (s 2) (by ring)
  have w3109 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs3110 : s 2 - q = (s 0 + 0 * K) := by clear * - hs3103; omega
  clear A3107
  have l3111 := L0 (0) (s 2 - q) (by clear * - hs3103; omega) (by clear * - m0 hs3103; omega)
  have l3112 := L7 (-1) (s 2 - q - 1) (by clear * - m7 hlast hs3103; omega) (by clear * - hs3103; omega)
  exact sub3113 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3103 hs3110

theorem sub3099 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordC ∨ [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7] ~r wordB := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ := c
  have A3100 := loc2t (s 0 + q)
  have w3101 := Wc (s 0) (s 0 + q) (by ring)
  have w3102 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs3103 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hq2 m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 g7 w3101 w3102 A3100; rcases A3100 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A3100
  rcases hs3103 with hs3103 | hs3103 | hs3103
  ·
    have l3104 := L2 (0) (s 0 + q) (by clear * - hs3103; omega) (by clear * - m2 hs3103; omega)
    have l3105 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs3103; omega) (by clear * - hs3103; omega)
    exact sub3106 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, hlast, j0, j1, j2, j3, j4, j5, j6, j7, n0, n1, n2, n3, n4, n5, n6, n7, k1, k2, k3, k4, k5, k6, k7, L0, L1, L2, L3, L4, L5, L6, L7, Wc, p0, p1, p2, p3, p4, p5, p6, p7, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 hs3103
  ·
    have l3345 := L4 (0) (s 0 + q) (by clear * - hs3103; omega) (by clear * - m4 hs3103; omega)
    have l3346 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs3103; omega) (by clear * - hs3103; omega)
    have A3347 := loc2u (s 0 - q)
    have w3348 := Wc (s 0 - q) (s 0) (by ring)
    have w3349 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 g7 w3101 hs3103 l3345 w3348 w3349 A3347; rcases A3347 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l3350 := L5 (0) (s 0 + q) (by clear * - hs3103; omega) (by clear * - m5 hs3103; omega)
    have l3351 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs3103; omega) (by clear * - hs3103; omega)
    have A3352 := loc2t (s 4 + q)
    have w3353 := Wc (s 4) (s 4 + q) (by ring)
    have w3354 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs3355 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j4 j5 j7 p5 p7 p0 g4 g5 g7 w3102 hs3103 l3351 w3354 A3352; rcases A3352 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A3352
    have l3356 := L7 (0) (s 4 + q) (by clear * - hs3355; omega) (by clear * - hs3355; omega)
    have l3357 := L7 (0) (s 4 + q - 1) (by clear * - hs3355; omega) (by clear * - hs3355; omega)
    have A3358 := loc2t (s 5 + q)
    have w3359 := Wc (s 5) (s 5 + q) (by ring)
    have w3360 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j6 j7 p6 p7 g6 g7 hs3103 hs3355 w3359 A3358; rcases A3358 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J8CycleWords
