import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 19

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-++--+--+, -++--+-+-, -++--+-++, -++--++--, -++--++-+, -++--+++-, -++--++++, -++-+---- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub12105 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs12029 : s 0 + q = (s 4 + 0 * K))
    (hs12102 : s 4 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w12027 := Wc (s 0) (s 0 + q) (by ring)
  have w12028 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l12096 := L4 (0) (s 0 + q) (by clear * - hs12029; omega) (by clear * - m4 hs12029; omega)
  have l12097 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs12029; omega) (by clear * - hs12029; omega)
  have w12100 := Wc (s 4 - q) (s 4) (by ring)
  have w12101 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l12103 := L0 (0) (s 4 - q) (by clear * - hs12029; omega) (by clear * - m0 hs12029; omega)
  have l12104 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs12029; omega) (by clear * - hs12029; omega)
  have A12106 := loc2u (s 0 - q)
  have w12107 := Wc (s 0 - q) (s 0) (by ring)
  have w12108 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs12109 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k3 k4 p1 p2 p3 p4 p5 p8 p0 g1 g2 g5 g8 hs12029 w12107 w12108 A12106; rcases A12106 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12106
  rcases hs12109 with hs12109 | hs12109 | hs12109 | hs12109 | hs12109
  ·
    have l12110 := L4 (-1) (s 0 - q) (by clear * - hs12109; omega) (by clear * - hs12109; omega)
    have l12111 := L4 (-1) (s 0 - q - 1) (by clear * - hs12109; omega) (by clear * - hs12109; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12027 l12096 w12108 l12111; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w12027 w12028 l12096 l12097 w12108 l12111; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w12027 w12028 l12096 l12097 w12108 l12111; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12027 l12096 w12108 l12111; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12027 l12096 w12108 l12111; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w12027 l12096 w12108 l12111; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12027 l12096 w12108 l12111; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w12027 l12096 w12108 l12111; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w12027 l12096 w12108 l12111; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T38
  ·
    have l12112 := L6 (-1) (s 0 - q) (by clear * - hs12109; omega) (by clear * - m6 hs12109; omega)
    have l12113 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs12109; omega) (by clear * - hs12109; omega)
    have A12114 := loc2t (s 6 + q)
    have w12115 := Wc (s 6) (s 6 + q) (by ring)
    have w12116 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs12117 : s 6 + q = (s 0 + 1 * K) := by clear * - hs12109; omega
    clear A12114
    have l12118 := L0 (1) (s 6 + q) (by clear * - hs12109; omega) (by clear * - m0 hs12109; omega)
    have l12119 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs12109; omega) (by clear * - hs12117; omega)
    have A12120 := loc2t (s 7 + q)
    have w12121 := Wc (s 7) (s 7 + q) (by ring)
    have w12122 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs12123 : ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j7 k3 p1 p2 p3 p7 g1 g2 g7 w12028 hs12029 l12097 w12107 hs12109 l12112 w12121 A12120; rcases A12120 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12120
    have l12124 := L0 (1) (s 7 + q) (by clear * - hs12123; omega) (by clear * - hs12123; omega)
    have l12125 := L0 (1) (s 7 + q - 1) (by clear * - hs12123; omega) (by clear * - hs12123; omega)
    have A12126 := loc2t (s 8 + q)
    have w12127 := Wc (s 8) (s 8 + q) (by ring)
    have w12128 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs12129 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) := by clear * - m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j7 k3 p1 p2 p3 p7 p8 p0 g1 g2 g7 hs12029 w12107 l12112 hs12117 w12127 w12128 A12126; rcases A12126 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12126
    rcases hs12129 with hs12129 | hs12129
    ·
      have l12130 := L0 (1) (s 8 + q) (by clear * - hs12129; omega) (by clear * - hs12129; omega)
      have l12131 := L0 (1) (s 8 + q - 1) (by clear * - hs12129; omega) (by clear * - hs12129; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12127 l12130; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12028 l12097 w12127 l12130; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12028 l12097 w12127 l12130; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12127 l12130; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12127 l12130; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 p0 g1 g2 g5 w12108 l12113 w12127 l12130; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12127 l12130; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w12127 l12130; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w12121 l12124 w12127 l12130; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T38
    ·
      have l12132 := L1 (1) (s 8 + q) (by clear * - hs12129; omega) (by clear * - m1 hs12129; omega)
      have l12133 := L0 (1) (s 8 + q - 1) (by clear * - m6 m7 hs12109; omega) (by clear * - hs12129; omega)
      have A12134 := loc2u (s 1 - q)
      have w12135 := Wc (s 1 - q) (s 1) (by ring)
      have w12136 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs12137 : s 1 - q = (s 8 - 1 * K) := by clear * - hs12129; omega
      clear A12134
      have l12138 := L8 (-1) (s 1 - q) (by clear * - hs12129; omega) (by clear * - m8 hlast hs12129; omega)
      have l12139 := L7 (-1) (s 1 - q - 1) (by clear * - hs12123; omega) (by clear * - hs12137; omega)
      have A12140 := loc2u (s 2 - q)
      have w12141 := Wc (s 2 - q) (s 2) (by ring)
      have w12142 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
      have hs12143 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by clear * - m1 m2 m3 hs12029 hs12129; omega
      clear A12140
      have l12144 := L8 (-1) (s 2 - q) (by clear * - hs12143; omega) (by clear * - hs12143; omega)
      have l12145 := L8 (-1) (s 2 - q - 1) (by clear * - hs12143; omega) (by clear * - hs12143; omega)
      have A12146 := loc2u (s 3 - q)
      have w12147 := Wc (s 3 - q) (s 3) (by ring)
      have w12148 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs12149 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by clear * - m1 m2 m3 hs12029 hs12129; omega
      clear A12146
      have l12150 := L8 (-1) (s 3 - q) (by clear * - hs12149; omega) (by clear * - hs12149; omega)
      have l12151 := L8 (-1) (s 3 - q - 1) (by clear * - hs12149; omega) (by clear * - hs12149; omega)
      have A12152 := loc2u (s 8 - q)
      have w12153 := Wc (s 8 - q) (s 8) (by ring)
      have w12154 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
      have hs12155 : s 8 - q = (s 5 + 0 * K) := by clear * - m4 m5 m6 m7 j1 j2 j7 p1 p2 p7 p8 p0 g1 g2 g7 w12028 hs12029 l12097 w12107 hs12109 l12112 hs12137 w12141 l12144 hs12149 w12153 w12154 A12152; rcases A12152 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12152
      have l12156 := L5 (0) (s 8 - q) (by clear * - hs12155; omega) (by clear * - m8 hlast hs12109; omega)
      have l12157 := L4 (0) (s 8 - q - 1) (by clear * - m4 hs12155; omega) (by clear * - hs12155; omega)
      have A12158 := loc2t (s 1 + q)
      have w12159 := Wc (s 1) (s 1 + q) (by ring)
      have w12160 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs12161 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hA m1 m2 m4 m5 j1 j2 j7 p1 p2 p7 p0 g1 g2 g7 hs12029 w12107 w12108 hs12109 l12112 l12113 hs12129 w12141 l12144 hs12155 w12159 w12160 A12158; rcases A12158 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12158
      have l12162 := L6 (0) (s 1 + q) (by clear * - hs12161; omega) (by clear * - hs12161; omega)
      have l12163 := L6 (0) (s 1 + q - 1) (by clear * - hs12161; omega) (by clear * - hs12161; omega)
      have A12164 := loc2t (s 2 + q)
      have w12165 := Wc (s 2) (s 2 + q) (by ring)
      have w12166 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - m1 m2 m3 m4 m5 j1 j2 j7 p1 p2 p7 g1 g2 g7 w12107 hs12109 l12112 hs12129 hs12155 hs12161 w12165 A12164; rcases A12164 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12167 := L6 (-1) (s 0 - q) (by clear * - hs12109; omega) (by clear * - hs12109; omega)
    have l12168 := L6 (-1) (s 0 - q - 1) (by clear * - hs12109; omega) (by clear * - hs12109; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12107 w12108 l12167 l12168; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w12028 l12097 w12107 w12108 l12167 l12168; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w12028 l12097 w12107 w12108 l12167 l12168; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12107 w12108 l12167 l12168; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12107 w12108 l12167 l12168; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k6 p1 p2 p3 p4 p5 p6 g1 g2 g5 w12107 w12108 l12167 l12168; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12107 w12108 l12167 l12168; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w12107 w12108 l12167 l12168; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w12107 w12108 l12167 l12168; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T38
  ·
    have l12169 := L7 (-1) (s 0 - q) (by clear * - hs12109; omega) (by clear * - m7 hs12109; omega)
    have l12170 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs12109; omega) (by clear * - hs12109; omega)
    have A12171 := loc2t (s 4 + q)
    have w12172 := Wc (s 4) (s 4 + q) (by ring)
    have w12173 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12174 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j4 j8 p8 g4 g8 hs12029 hs12109 w12172 w12173 A12171; rcases A12171 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12171
    rcases hs12174 with hs12174 | hs12174
    ·
      have l12175 := L7 (0) (s 4 + q) (by clear * - hs12174; omega) (by clear * - hs12174; omega)
      have l12176 := L7 (0) (s 4 + q - 1) (by clear * - hs12174; omega) (by clear * - hs12174; omega)
      have A12177 := loc2t (s 5 + q)
      have w12178 := Wc (s 5) (s 5 + q) (by ring)
      have w12179 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs12180 : s 5 + q = (s 8 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 j4 j6 j7 p5 p6 p7 g4 g6 g7 hs12109 w12173 hs12174 l12176 w12178 w12179 A12177; rcases A12177 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12177
      have l12181 := L8 (0) (s 5 + q) (by clear * - hs12180; omega) (by clear * - m5 m6 hs12109; omega)
      have l12182 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs12174; omega) (by clear * - hs12180; omega)
      have A12183 := loc2t (s 6 + q)
      have w12184 := Wc (s 6) (s 6 + q) (by ring)
      have w12185 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs12186 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m5 m6 hs12109 hs12180; omega
      clear A12183
      have l12187 := L8 (0) (s 6 + q) (by clear * - hs12186; omega) (by clear * - hs12186; omega)
      have l12188 := L8 (0) (s 6 + q - 1) (by clear * - hs12186; omega) (by clear * - hs12186; omega)
      have A12189 := loc2t (s 7 + q)
      have w12190 := Wc (s 7) (s 7 + q) (by ring)
      have w12191 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs12192 : s 7 + q = (s 0 + 1 * K) := by clear * - hs12109; omega
      clear A12189
      have l12193 := L0 (1) (s 7 + q) (by clear * - hs12192; omega) (by clear * - m0 hs12109; omega)
      have l12194 := L8 (0) (s 7 + q - 1) (by clear * - m6 hs12186; omega) (by clear * - hs12109; omega)
      have A12195 := loc2u (s 3 - q)
      have w12196 := Wc (s 3 - q) (s 3) (by ring)
      have w12197 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs12198 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by clear * - m0 m1 m2 m3 j3 j6 j7 p6 p7 p0 g3 g6 g7 w12028 hs12029 l12097 hs12109 hs12174 w12178 hs12180 l12181 hs12186 w12197 A12195; rcases A12195 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12195
      have l12199 := L8 (-1) (s 3 - q) (by clear * - hs12198; omega) (by clear * - hs12198; omega)
      have l12200 := L8 (-1) (s 3 - q - 1) (by clear * - hs12198; omega) (by clear * - hs12198; omega)
      have A12201 := loc2t (s 3 + q)
      have w12202 := Wc (s 3) (s 3 + q) (by ring)
      have w12203 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      exfalso; (clear * - hA m0 m1 m2 m5 m6 j1 j2 p1 p2 p3 g1 g2 hs12029 w12107 hs12109 l12169 hs12174 hs12180 hs12198 w12203 A12201; rcases A12201 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l12204 := L8 (0) (s 4 + q) (by clear * - hs12174; omega) (by clear * - hs12174; omega)
      have l12205 := L8 (0) (s 4 + q - 1) (by clear * - hs12174; omega) (by clear * - hs12174; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12027 l12096 w12172 l12204; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12027 w12028 l12096 l12097 w12172 l12204; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12027 w12028 l12096 l12097 w12172 l12204; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12027 l12096 w12172 l12204; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12027 l12096 w12172 l12204; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w12027 l12096 w12172 l12204; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12027 l12096 w12172 l12204; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w12027 l12096 w12172 l12204; omega
      have e8 : v 8 = 1 := by clear * - j8 p8 g8 w12027 l12096 w12107 l12169 w12172 l12204; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T38
  ·
    have l12206 := L8 (-1) (s 0 - q) (by clear * - hs12109; omega) (by clear * - hs12109; omega)
    have l12207 := L8 (-1) (s 0 - q - 1) (by clear * - hs12109; omega) (by clear * - hs12109; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12107 l12206; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12028 l12097 w12107 l12206; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12028 l12097 w12107 l12206; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12107 l12206; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12107 l12206; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g8 w12107 l12206; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12107 l12206; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w12107 l12206; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g8 w12107 l12206; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T38

theorem sub12098 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs12029 : s 0 + q = (s 4 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w12027 := Wc (s 0) (s 0 + q) (by ring)
  have w12028 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l12096 := L4 (0) (s 0 + q) (by clear * - hs12029; omega) (by clear * - m4 hs12029; omega)
  have l12097 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs12029; omega) (by clear * - hs12029; omega)
  have A12099 := loc2u (s 4 - q)
  have w12100 := Wc (s 4 - q) (s 4) (by ring)
  have w12101 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs12102 : s 4 - q = (s 0 + 0 * K) := by clear * - hs12029; omega
  clear A12099
  have l12103 := L0 (0) (s 4 - q) (by clear * - hs12029; omega) (by clear * - m0 hs12029; omega)
  have l12104 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs12029; omega) (by clear * - hs12029; omega)
  exact sub12105 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs12029 hs12102

theorem sub12025 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12026 := loc2t (s 0 + q)
  have w12027 := Wc (s 0) (s 0 + q) (by ring)
  have w12028 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs12029 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k3 k4 p1 p2 p3 p4 p5 p8 p0 g1 g2 g5 g8 w12027 w12028 A12026; rcases A12026 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12026
  rcases hs12029 with hs12029 | hs12029 | hs12029 | hs12029 | hs12029 | hs12029 | hs12029 | hs12029
  ·
    have l12030 := L0 (0) (s 0 + q) (by clear * - hs12029; omega) (by clear * - hs12029; omega)
    have l12031 := L0 (0) (s 0 + q - 1) (by clear * - hs12029; omega) (by clear * - hs12029; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12028 l12031; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g8 w12028 l12031; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g8 w12028 l12031; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12028 l12031; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12028 l12031; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g8 w12028 l12031; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12028 l12031; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w12028 l12031; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g8 w12028 l12031; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T38
  ·
    have l12032 := L3 (0) (s 0 + q) (by clear * - hs12029; omega) (by clear * - m3 hs12029; omega)
    have l12033 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12029; omega) (by clear * - hs12029; omega)
    have A12034 := loc2u (s 3 - q)
    have w12035 := Wc (s 3 - q) (s 3) (by ring)
    have w12036 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs12037 : s 3 - q = (s 0 + 0 * K) := by clear * - hs12029; omega
    clear A12034
    have l12038 := L0 (0) (s 3 - q) (by clear * - hs12029; omega) (by clear * - m0 hs12029; omega)
    have l12039 := L8 (-1) (s 3 - q - 1) (by clear * - m8 hlast hs12029; omega) (by clear * - hs12029; omega)
    have A12040 := loc2t (s 3 + q)
    have w12041 := Wc (s 3) (s 3 + q) (by ring)
    have w12042 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12043 : s 3 + q = (s 6 + 0 * K) ∨ s 3 + q = (s 7 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j4 p1 p2 p3 p4 p0 g1 g2 g4 w12027 w12028 hs12029 l12032 l12033 w12041 w12042 A12040; rcases A12040 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12040
    rcases hs12043 with hs12043 | hs12043
    ·
      have l12044 := L6 (0) (s 3 + q) (by clear * - hs12043; omega) (by clear * - m6 hs12043; omega)
      have l12045 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs12043; omega) (by clear * - hs12043; omega)
      have A12046 := loc2t (s 2 + q)
      have w12047 := Wc (s 2) (s 2 + q) (by ring)
      have w12048 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs12049 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m6 m7 m8 hlast j1 j2 j4 p1 p2 p4 g1 g2 g4 w12027 hs12029 l12032 hs12043 w12047 w12048 A12046; rcases A12046 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12046
      have l12050 := L5 (0) (s 2 + q) (by clear * - hs12049; omega) (by clear * - hs12049; omega)
      have l12051 := L5 (0) (s 2 + q - 1) (by clear * - hs12049; omega) (by clear * - hs12049; omega)
      have A12052 := loc2t (s 6 + q)
      have w12053 := Wc (s 6) (s 6 + q) (by ring)
      have w12054 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs12055 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hA m1 m3 m4 m6 m7 m8 hlast j1 j2 p1 p2 p3 p6 g1 g2 w12027 hs12029 l12032 w12041 w12042 hs12043 l12044 l12045 hs12049 w12053 w12054 A12052; rcases A12052 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12052
      have l12056 := L1 (1) (s 6 + q) (by clear * - hs12055; omega) (by clear * - hs12055; omega)
      have l12057 := L1 (1) (s 6 + q - 1) (by clear * - hs12055; omega) (by clear * - hs12055; omega)
      have A12058 := loc2t (s 7 + q)
      have w12059 := Wc (s 7) (s 7 + q) (by ring)
      have w12060 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (clear * - m0 m3 m4 m6 m7 m8 hlast j1 j2 j7 p1 p2 p7 g1 g2 g7 w12027 hs12029 l12032 w12041 l12044 hs12049 hs12055 w12059 A12058; rcases A12058 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l12061 := L7 (0) (s 3 + q) (by clear * - hs12043; omega) (by clear * - m7 hs12043; omega)
      have l12062 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs12043; omega) (by clear * - hs12043; omega)
      have A12063 := loc2t (s 1 + q)
      have w12064 := Wc (s 1) (s 1 + q) (by ring)
      have w12065 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs12066 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j1 j2 j4 j6 p1 p2 p3 p4 p6 g1 g2 g4 g6 w12027 hs12029 l12032 w12042 hs12043 l12062 w12064 w12065 A12063; rcases A12063 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12063
      have l12067 := L3 (0) (s 1 + q) (by clear * - hs12066; omega) (by clear * - hs12066; omega)
      have l12068 := L3 (0) (s 1 + q - 1) (by clear * - hs12066; omega) (by clear * - hs12066; omega)
      have A12069 := loc2t (s 2 + q)
      have w12070 := Wc (s 2) (s 2 + q) (by ring)
      have w12071 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs12072 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m4 m7 m8 hlast j1 j2 j4 j6 p1 p2 p3 p4 p6 g1 g2 g4 g6 w12027 l12032 w12042 hs12043 l12062 hs12066 w12070 w12071 A12069; rcases A12069 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12069
      have l12073 := L6 (0) (s 2 + q) (by clear * - hs12072; omega) (by clear * - hs12072; omega)
      have l12074 := L6 (0) (s 2 + q - 1) (by clear * - hs12072; omega) (by clear * - hs12072; omega)
      have A12075 := loc2t (s 5 + q)
      have w12076 := Wc (s 5) (s 5 + q) (by ring)
      have w12077 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs12078 : s 5 + q = (s 8 + 0 * K) := by clear * - m0 m2 m4 m5 m7 m8 hlast j1 j2 j4 j6 p1 p2 p3 p4 p5 p6 g1 g2 g4 g6 w12027 l12032 w12042 l12062 hs12066 hs12072 w12076 w12077 A12075; rcases A12075 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12075
      have l12079 := L8 (0) (s 5 + q) (by clear * - hs12078; omega) (by clear * - m8 hlast hs12078; omega)
      have l12080 := L7 (0) (s 5 + q - 1) (by clear * - m4 hs12043 hs12066; omega) (by clear * - hs12078; omega)
      have A12081 := loc2t (s 4 + q)
      have w12082 := Wc (s 4) (s 4 + q) (by ring)
      have w12083 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs12084 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m4 hs12043 hs12066 hs12078; omega
      clear A12081
      have l12085 := L7 (0) (s 4 + q) (by clear * - hs12084; omega) (by clear * - hs12084; omega)
      have l12086 := L7 (0) (s 4 + q - 1) (by clear * - hs12084; omega) (by clear * - hs12084; omega)
      have A12087 := loc2t (s 6 + q)
      have w12088 := Wc (s 6) (s 6 + q) (by ring)
      have w12089 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs12090 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m4 m5 m8 hlast j1 j2 j6 p1 p2 p3 g1 g2 g6 hs12029 w12042 hs12043 l12062 hs12066 hs12072 hs12078 w12088 w12089 A12087; rcases A12087 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12087
      have l12091 := L8 (0) (s 6 + q) (by clear * - hs12090; omega) (by clear * - hs12090; omega)
      have l12092 := L8 (0) (s 6 + q - 1) (by clear * - hs12090; omega) (by clear * - hs12090; omega)
      have A12093 := loc2t (s 7 + q)
      have w12094 := Wc (s 7) (s 7 + q) (by ring)
      have w12095 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      exfalso; (clear * - hA m4 m5 j1 j2 j4 p1 p2 p4 p5 p0 g1 g2 g4 w12027 w12028 hs12029 l12032 l12033 hs12043 hs12066 w12077 l12080 hs12090 w12094 A12093; rcases A12093 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12096 := L4 (0) (s 0 + q) (by clear * - hs12029; omega) (by clear * - m4 hs12029; omega)
    have l12097 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs12029; omega) (by clear * - hs12029; omega)
    exact sub12098 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs12029
  ·
    have l12208 := L4 (0) (s 0 + q) (by clear * - hs12029; omega) (by clear * - hs12029; omega)
    have l12209 := L4 (0) (s 0 + q - 1) (by clear * - hs12029; omega) (by clear * - hs12029; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12027 w12028 l12208 l12209; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k3 k4 p1 p2 p3 p4 g1 g2 w12027 w12028 l12208 l12209; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k3 k4 p1 p2 p3 p4 g1 g2 w12027 w12028 l12208 l12209; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12027 w12028 l12208 l12209; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12027 w12028 l12208 l12209; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w12027 w12028 l12208 l12209; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12027 w12028 l12208 l12209; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w12027 w12028 l12208 l12209; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k7 p5 p6 p7 p8 p0 g5 g8 w12027 w12028 l12208 l12209; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T38
  ·
    have l12210 := L6 (0) (s 0 + q) (by clear * - hs12029; omega) (by clear * - m6 hs12029; omega)
    have l12211 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs12029; omega) (by clear * - hs12029; omega)
    have A12212 := loc2t (s 2 + q)
    have w12213 := Wc (s 2) (s 2 + q) (by ring)
    have w12214 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs12215 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j2 j7 p1 p2 p7 g1 g2 g7 w12027 hs12029 l12210 w12213 w12214 A12212; rcases A12212 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12212
    have l12216 := L8 (0) (s 2 + q) (by clear * - hs12215; omega) (by clear * - hs12215; omega)
    have l12217 := L8 (0) (s 2 + q - 1) (by clear * - hs12215; omega) (by clear * - hs12215; omega)
    have A12218 := loc2t (s 3 + q)
    have w12219 := Wc (s 3) (s 3 + q) (by ring)
    have w12220 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12221 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m2 m3 m4 m5 hs12029 hs12215; omega
    clear A12218
    have l12222 := L8 (0) (s 3 + q) (by clear * - hs12221; omega) (by clear * - hs12221; omega)
    have l12223 := L8 (0) (s 3 + q - 1) (by clear * - hs12221; omega) (by clear * - hs12221; omega)
    have A12224 := loc2t (s 4 + q)
    have w12225 := Wc (s 4) (s 4 + q) (by ring)
    have w12226 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 p3 p4 g3 g4 hs12029 w12213 hs12215 l12216 w12225 A12224; rcases A12224 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12227 := L6 (0) (s 0 + q) (by clear * - hs12029; omega) (by clear * - hs12029; omega)
    have l12228 := L6 (0) (s 0 + q - 1) (by clear * - hs12029; omega) (by clear * - hs12029; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12027 w12028 l12227 l12228; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k6 p1 p2 p3 p4 p5 p6 g1 g2 g5 w12027 w12028 l12227 l12228; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k6 p1 p2 p3 p4 p5 p6 g1 g2 g5 w12027 w12028 l12227 l12228; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12027 w12028 l12227 l12228; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12027 w12028 l12227 l12228; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k6 p1 p2 p3 p4 p5 p6 g1 g2 g5 w12027 w12028 l12227 l12228; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12027 w12028 l12227 l12228; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w12027 w12028 l12227 l12228; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w12027 w12028 l12227 l12228; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T38
  ·
    have l12229 := L7 (0) (s 0 + q) (by clear * - hs12029; omega) (by clear * - m7 hs12029; omega)
    have l12230 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs12029; omega) (by clear * - hs12029; omega)
    have A12231 := loc2t (s 3 + q)
    have w12232 := Wc (s 3) (s 3 + q) (by ring)
    have w12233 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12234 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w12027 hs12029 l12229 w12233 A12231; rcases A12231 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12231
    have l12235 := L8 (0) (s 3 + q) (by clear * - hs12234; omega) (by clear * - hs12234; omega)
    have l12236 := L8 (0) (s 3 + q - 1) (by clear * - hs12234; omega) (by clear * - hs12234; omega)
    have A12237 := loc2t (s 4 + q)
    have w12238 := Wc (s 4) (s 4 + q) (by ring)
    have w12239 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 p4 g3 g4 hs12029 w12233 hs12234 l12236 w12238 A12237; rcases A12237 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12240 := L8 (0) (s 0 + q) (by clear * - hs12029; omega) (by clear * - hs12029; omega)
    have l12241 := L8 (0) (s 0 + q - 1) (by clear * - hs12029; omega) (by clear * - hs12029; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12027 l12240; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g8 w12027 l12240; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g8 w12027 l12240; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12027 l12240; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12027 l12240; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g8 w12027 l12240; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12027 l12240; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w12027 l12240; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g8 w12027 l12240; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T38
theorem sub12242 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12243 := loc2t (s 0 + q)
  have w12244 := Wc (s 0) (s 0 + q) (by ring)
  have w12245 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs12246 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k3 k4 p1 p2 p3 p4 p5 p8 p0 g0 g1 g2 g5 g8 w12244 w12245 A12243; rcases A12243 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12243
  rcases hs12246 with hs12246 | hs12246 | hs12246 | hs12246 | hs12246 | hs12246 | hs12246 | hs12246
  ·
    have l12247 := L0 (0) (s 0 + q) (by clear * - hs12246; omega) (by clear * - hs12246; omega)
    have l12248 := L0 (0) (s 0 + q - 1) (by clear * - hs12246; omega) (by clear * - hs12246; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12245 l12248; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 w12245 l12248; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 w12245 l12248; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12245 l12248; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12245 l12248; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 w12245 l12248; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12245 l12248; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 w12245 l12248; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w12245 l12248; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
  ·
    have l12249 := L3 (0) (s 0 + q) (by clear * - hs12246; omega) (by clear * - m3 hs12246; omega)
    have l12250 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12246; omega) (by clear * - hs12246; omega)
    have A12251 := loc2t (s 3 + q)
    have w12252 := Wc (s 3) (s 3 + q) (by ring)
    have w12253 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12254 : s 3 + q = (s 6 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j4 j8 p1 p2 p3 p4 p8 p0 g1 g2 g4 g8 w12244 w12245 hs12246 l12249 l12250 w12252 w12253 A12251; rcases A12251 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12251
    have l12255 := L6 (0) (s 3 + q) (by clear * - hs12254; omega) (by clear * - m6 hs12254; omega)
    have l12256 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs12254; omega) (by clear * - hs12254; omega)
    have A12257 := loc2t (s 2 + q)
    have w12258 := Wc (s 2) (s 2 + q) (by ring)
    have w12259 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs12260 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m6 m7 m8 hlast j1 j2 j4 p1 p2 p4 g1 g2 g4 w12244 hs12246 l12249 hs12254 w12258 w12259 A12257; rcases A12257 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12257
    have l12261 := L5 (0) (s 2 + q) (by clear * - hs12260; omega) (by clear * - hs12260; omega)
    have l12262 := L5 (0) (s 2 + q - 1) (by clear * - hs12260; omega) (by clear * - hs12260; omega)
    have A12263 := loc2t (s 5 + q)
    have w12264 := Wc (s 5) (s 5 + q) (by ring)
    have w12265 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs12266 : s 5 + q = (s 1 + 1 * K) := by clear * - m3 m4 m6 m7 m8 hlast j1 j2 j4 j8 p1 p2 p3 p4 p5 p8 p0 g1 g2 g4 g8 w12244 w12245 hs12246 l12249 l12250 w12253 hs12254 l12256 w12259 hs12260 l12262 w12264 w12265 A12263; rcases A12263 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12263
    have l12267 := L1 (1) (s 5 + q) (by clear * - hs12266; omega) (by clear * - hq1 hs12260; omega)
    have l12268 := L0 (1) (s 5 + q - 1) (by clear * - m0 hs12266; omega) (by clear * - hs12266; omega)
    have A12269 := loc2t (s 1 + q)
    have w12270 := Wc (s 1) (s 1 + q) (by ring)
    have w12271 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs12272 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m0 m6 m7 m8 hlast j1 j4 p1 p4 g1 g4 w12244 hs12246 l12249 hs12254 hs12260 hs12266 w12270 A12269; rcases A12269 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12269
    have l12273 := L3 (0) (s 1 + q) (by clear * - hs12272; omega) (by clear * - hs12272; omega)
    have l12274 := L3 (0) (s 1 + q - 1) (by clear * - hs12272; omega) (by clear * - hs12272; omega)
    have A12275 := loc2t (s 6 + q)
    have w12276 := Wc (s 6) (s 6 + q) (by ring)
    have w12277 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs12278 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - m4 m6 m7 m8 hlast j2 j6 p6 g2 g6 hs12246 w12259 hs12260 l12262 hs12266 hs12272 w12276 A12275; rcases A12275 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12275
    have l12279 := L1 (1) (s 6 + q) (by clear * - hs12278; omega) (by clear * - hs12278; omega)
    have l12280 := L1 (1) (s 6 + q - 1) (by clear * - hs12278; omega) (by clear * - hs12278; omega)
    have A12281 := loc2t (s 4 + q)
    have w12282 := Wc (s 4) (s 4 + q) (by ring)
    have w12283 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12284 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - m3 m4 m6 m7 m8 hlast j1 j2 j4 j8 p1 p2 p4 p8 p0 g1 g2 g4 g8 w12244 w12245 hs12246 l12249 l12250 hs12254 hs12260 w12276 l12279 w12282 w12283 A12281; rcases A12281 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12281
    have l12285 := L0 (1) (s 4 + q) (by clear * - hs12284; omega) (by clear * - hs12284; omega)
    have l12286 := L0 (1) (s 4 + q - 1) (by clear * - hs12284; omega) (by clear * - hs12284; omega)
    have A12287 := loc2t (s 7 + q)
    have w12288 := Wc (s 7) (s 7 + q) (by ring)
    have w12289 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs12290 : s 7 + q = (s 2 + 1 * K) := by clear * - m6 m7 m8 hlast j1 j2 j8 p1 p2 p7 p8 p0 g1 g2 g8 w12244 w12245 hs12246 l12249 l12250 w12252 hs12254 l12255 hs12260 hs12266 hs12284 w12288 w12289 A12287; rcases A12287 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12287
    have l12291 := L2 (1) (s 7 + q) (by clear * - hs12290; omega) (by clear * - m2 hs12290; omega)
    have l12292 := L1 (1) (s 7 + q - 1) (by clear * - m1 hs12290; omega) (by clear * - hs12290; omega)
    have A12293 := loc2t (s 8 + q)
    have w12294 := Wc (s 8) (s 8 + q) (by ring)
    have w12295 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs12296 : ((s 2 + 1 * K) < s 8 + q ∧ s 8 + q < (s 3 + 1 * K)) := by clear * - m7 m8 hlast hs12246 hs12290; omega
    clear A12293
    have l12297 := L2 (1) (s 8 + q) (by clear * - hs12296; omega) (by clear * - hs12296; omega)
    have l12298 := L2 (1) (s 8 + q - 1) (by clear * - hs12296; omega) (by clear * - hs12296; omega)
    have A12299 := loc2u (s 0 - q)
    have w12300 := Wc (s 0 - q) (s 0) (by ring)
    have w12301 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - m4 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w12244 w12245 l12249 l12250 hs12254 hs12260 hs12284 hs12290 w12301 A12299; rcases A12299 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12302 := L4 (0) (s 0 + q) (by clear * - hs12246; omega) (by clear * - m4 hs12246; omega)
    have l12303 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs12246; omega) (by clear * - hs12246; omega)
    have A12304 := loc2u (s 0 - q)
    have w12305 := Wc (s 0 - q) (s 0) (by ring)
    have w12306 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs12307 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 6 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j8 k3 k4 p1 p2 p3 p4 p5 p8 p0 g0 g1 g2 g5 g8 hs12246 w12305 w12306 A12304; rcases A12304 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12304
    rcases hs12307 with hs12307 | hs12307 | hs12307 | hs12307 | hs12307
    ·
      have l12308 := L4 (-1) (s 0 - q) (by clear * - hs12307; omega) (by clear * - hs12307; omega)
      have l12309 := L4 (-1) (s 0 - q - 1) (by clear * - hs12307; omega) (by clear * - hs12307; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w12244 l12302 w12306 l12309; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w12244 w12245 l12302 l12303 w12306 l12309; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w12244 w12245 l12302 l12303 w12306 l12309; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12244 l12302 w12306 l12309; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12244 l12302 w12306 l12309; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w12244 l12302 w12306 l12309; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12244 l12302 w12306 l12309; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w12244 l12302 w12306 l12309; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w12244 l12302 w12306 l12309; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
    ·
      have l12310 := L6 (-1) (s 0 - q) (by clear * - hs12307; omega) (by clear * - m6 hs12307; omega)
      have l12311 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs12307; omega) (by clear * - hs12307; omega)
      have A12312 := loc2t (s 4 + q)
      have w12313 := Wc (s 4) (s 4 + q) (by ring)
      have w12314 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs12315 : ((s 6 + 0 * K) < s 4 + q ∧ s 4 + q < (s 7 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j8 k3 k4 p1 p2 p3 p4 p8 p0 g1 g2 g8 w12244 hs12246 l12302 hs12307 w12313 A12312; rcases A12312 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A12312
      rcases hs12315 with hs12315 | hs12315 | hs12315
      ·
        have l12316 := L6 (0) (s 4 + q) (by clear * - hs12315; omega) (by clear * - hs12315; omega)
        have l12317 := L6 (0) (s 4 + q - 1) (by clear * - hs12315; omega) (by clear * - hs12315; omega)
        have A12318 := loc2t (s 6 + q)
        have w12319 := Wc (s 6) (s 6 + q) (by ring)
        have w12320 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
        have hs12321 : s 6 + q = (s 0 + 1 * K) := by clear * - hs12307; omega
        clear A12318
        have l12322 := L0 (1) (s 6 + q) (by clear * - hs12307; omega) (by clear * - m0 hs12307; omega)
        have l12323 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs12307; omega) (by clear * - hs12307; omega)
        have A12324 := loc2u (s 4 - q)
        have w12325 := Wc (s 4 - q) (s 4) (by ring)
        have w12326 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
        have hs12327 : s 4 - q = (s 0 + 0 * K) := by clear * - hs12246; omega
        clear A12324
        have l12328 := L0 (0) (s 4 - q) (by clear * - hs12246; omega) (by clear * - m0 hs12246; omega)
        have l12329 := L8 (-1) (s 4 - q - 1) (by clear * - m8 hlast hs12246; omega) (by clear * - hs12246; omega)
        have A12330 := loc2u (s 7 - q)
        have w12331 := Wc (s 7 - q) (s 7) (by ring)
        have w12332 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
        have hs12333 : s 7 - q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 7 - q ∧ s 7 - q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m5 m7 m8 hlast j4 j7 p7 g4 g7 hs12307 w12314 hs12315 l12317 w12331 A12330; rcases A12330 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A12330
        rcases hs12333 with hs12333 | hs12333
        ·
          have l12334 := L5 (0) (s 7 - q) (by clear * - hs12333; omega) (by clear * - m7 m8 hlast hs12307; omega)
          have l12335 := L4 (0) (s 7 - q - 1) (by clear * - hs12315; omega) (by clear * - hs12333; omega)
          have A12336 := loc2t (s 3 + q)
          have w12337 := Wc (s 3) (s 3 + q) (by ring)
          have w12338 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
          have hs12339 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m7 m8 hlast j1 j2 p1 p2 p3 g1 g2 w12244 hs12246 l12302 hs12307 w12313 hs12315 l12316 w12338 A12336; rcases A12336 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A12336
          rcases hs12339 with hs12339 | hs12339
          ·
            have l12340 := L5 (0) (s 3 + q) (by clear * - hs12339; omega) (by clear * - hs12339; omega)
            have l12341 := L5 (0) (s 3 + q - 1) (by clear * - hs12339; omega) (by clear * - hs12339; omega)
            have e0 : v 0 = -1 := by clear * - j0 j8 p4 p8 p0 g0 g8 w12305 l12310 w12314 l12317 w12331 l12334 w12337 l12340; omega
            have e1 : v 1 = 1 := by clear * - j1 j2 p1 p2 p3 p4 g1 g2 w12305 l12310 w12314 l12317 w12337 w12338 l12340 l12341; omega
            have e2 : v 2 = 1 := by clear * - j1 j2 p1 p2 p3 p4 g1 g2 w12305 l12310 w12314 l12317 w12337 w12338 l12340 l12341; omega
            have e3 : v 3 = -1 := by clear * - j3 g3 w12337 w12338 l12340 l12341; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w12313 w12314 l12316 l12317; omega
            have e5 : v 5 = 1 := by clear * - j5 p4 p5 g5 w12313 w12314 l12316 l12317 w12337 l12340; omega
            have e6 : v 6 = -1 := by clear * - j6 p4 p6 g6 w12314 l12317 w12337 l12340; omega
            have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w12314 l12317 w12331 l12334 w12337 l12340; omega
            have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p8 p0 g8 w12305 l12310 w12314 l12317 w12331 l12334 w12337 l12340; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
          ·
            have l12342 := L6 (0) (s 3 + q) (by clear * - hs12339; omega) (by clear * - m3 hs12315; omega)
            have l12343 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs12339; omega) (by clear * - hs12339; omega)
            have A12344 := loc2t (s 5 + q)
            have w12345 := Wc (s 5) (s 5 + q) (by ring)
            have w12346 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
            have hs12347 : s 5 + q = (s 7 + 0 * K) := by clear * - hs12333; omega
            clear A12344
            have l12348 := L7 (0) (s 5 + q) (by clear * - hs12333; omega) (by clear * - m7 hs12333; omega)
            have l12349 := L6 (0) (s 5 + q - 1) (by clear * - m4 hs12315; omega) (by clear * - hs12333; omega)
            have A12350 := loc2t (s 7 + q)
            have w12351 := Wc (s 7) (s 7 + q) (by ring)
            have w12352 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
            have hs12353 : ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by clear * - hA m1 m2 m7 m8 hlast j1 j2 p1 p2 p7 g1 g2 hs12246 w12305 l12310 hs12315 hs12321 hs12333 hs12339 w12352 A12350; rcases A12350 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
            clear A12350
            have l12354 := L3 (1) (s 7 + q) (by clear * - hs12353; omega) (by clear * - hs12353; omega)
            have l12355 := L3 (1) (s 7 + q - 1) (by clear * - hs12353; omega) (by clear * - hs12353; omega)
            have e0 : v 0 = -1 := by clear * - j0 j8 p4 p8 p0 g0 g8 w12305 l12310 w12314 l12317 w12351 l12354; omega
            have e1 : v 1 = 1 := by clear * - j1 j2 j8 p1 p2 p3 p4 p8 p0 g1 g2 g8 w12305 w12306 l12310 l12311 w12314 l12317 w12338 l12343 w12351 l12354; omega
            have e2 : v 2 = 1 := by clear * - j1 j2 j8 p1 p2 p3 p4 p8 p0 g1 g2 g8 w12305 w12306 l12310 l12311 w12314 l12317 w12338 l12343 w12351 l12354; omega
            have e3 : v 3 = -1 := by clear * - j0 j8 k3 p4 p8 p0 g3 g8 w12305 l12310 w12314 l12317 w12351 l12354; omega
            have e4 : v 4 = -1 := by clear * - j4 g4 w12313 w12314 l12316 l12317; omega
            have e5 : v 5 = 1 := by clear * - j5 j8 p4 p5 p8 p0 g5 g8 w12306 l12311 w12313 w12314 l12316 l12317 w12351 l12354; omega
            have e6 : v 6 = -1 := by clear * - j0 j8 k6 p4 p8 p0 g6 g8 w12305 l12310 w12314 l12317 w12351 l12354; omega
            have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w12314 l12317 w12351 l12354; omega
            have e8 : v 8 = -1 := by clear * - j0 j8 k8 p4 p8 p0 g8 w12305 l12310 w12314 l12317 w12351 l12354; omega
            rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
        ·
          have l12356 := L5 (0) (s 7 - q) (by clear * - hs12333; omega) (by clear * - hs12333; omega)
          have l12357 := L5 (0) (s 7 - q - 1) (by clear * - hs12333; omega) (by clear * - hs12333; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p7 p8 p0 g0 g8 w12305 l12310 w12331 w12332 l12356 l12357; omega
          have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j8 k3 p1 p2 p3 p4 p7 p8 p0 g1 g2 g8 w12305 l12310 w12314 l12317 w12331 w12332 l12356 l12357; omega
          have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j8 k3 p1 p2 p3 p4 p7 p8 p0 g1 g2 g8 w12305 l12310 w12314 l12317 w12331 w12332 l12356 l12357; omega
          have e3 : v 3 = -1 := by clear * - j0 j8 k3 p7 p8 p0 g3 g8 w12305 l12310 w12331 w12332 l12356 l12357; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w12313 w12314 l12316 l12317; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p7 g5 w12313 l12316 w12332 l12357; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 p7 g6 w12332 l12357; omega
          have e7 : v 7 = 1 := by clear * - j7 g7 w12331 w12332 l12356 l12357; omega
          have e8 : v 8 = -1 := by clear * - j0 j8 k8 p7 p8 p0 g8 w12305 l12310 w12331 w12332 l12356 l12357; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
      ·
        have l12358 := L8 (0) (s 4 + q) (by clear * - hs12315; omega) (by clear * - m4 m5 hs12307; omega)
        have l12359 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs12315; omega) (by clear * - hs12315; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12244 l12302 w12313 l12358; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12244 w12245 l12302 l12303 w12313 l12358; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12244 w12245 l12302 l12303 w12313 l12358; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12244 l12302 w12313 l12358; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12244 l12302 w12313 l12358; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p0 g5 w12306 l12311 w12313 l12358; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12244 l12302 w12313 l12358; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 k6 p4 p5 p6 p7 p0 g5 g7 w12244 w12245 l12302 l12303 w12313 w12314 l12358 l12359; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12244 l12302 w12313 l12358; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
      ·
        have l12360 := L8 (0) (s 4 + q) (by clear * - hs12315; omega) (by clear * - hs12315; omega)
        have l12361 := L8 (0) (s 4 + q - 1) (by clear * - hs12315; omega) (by clear * - hs12315; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12244 l12302 w12313 l12360; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12244 w12245 l12302 l12303 w12313 l12360; omega
        have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12244 w12245 l12302 l12303 w12313 l12360; omega
        have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12244 l12302 w12313 l12360; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12244 l12302 w12313 l12360; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p0 g5 w12306 l12311 w12313 l12360; omega
        have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12244 l12302 w12313 l12360; omega
        have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w12244 l12302 w12313 l12360; omega
        have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12244 l12302 w12313 l12360; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
    ·
      have l12362 := L6 (-1) (s 0 - q) (by clear * - hs12307; omega) (by clear * - hs12307; omega)
      have l12363 := L6 (-1) (s 0 - q - 1) (by clear * - hs12307; omega) (by clear * - hs12307; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w12305 w12306 l12362 l12363; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w12245 l12303 w12305 w12306 l12362 l12363; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 g1 g2 w12245 l12303 w12305 w12306 l12362 l12363; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12305 w12306 l12362 l12363; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12305 w12306 l12362 l12363; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k6 p1 p2 p3 p4 p5 p6 g1 g2 g5 w12305 w12306 l12362 l12363; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12305 w12306 l12362 l12363; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w12305 w12306 l12362 l12363; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w12305 w12306 l12362 l12363; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
    ·
      have l12364 := L8 (-1) (s 0 - q) (by clear * - hs12307; omega) (by clear * - hq1 hq2; omega)
      have l12365 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs12307; omega) (by clear * - hs12307; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12305 l12364; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12245 l12303 w12305 l12364; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12245 l12303 w12305 l12364; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12305 l12364; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12305 l12364; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g7 w12305 w12306 l12364 l12365; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12305 l12364; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g7 w12305 w12306 l12364 l12365; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12305 l12364; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
    ·
      have l12366 := L8 (-1) (s 0 - q) (by clear * - hs12307; omega) (by clear * - hs12307; omega)
      have l12367 := L8 (-1) (s 0 - q - 1) (by clear * - hs12307; omega) (by clear * - hs12307; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12305 l12366; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12245 l12303 w12305 l12366; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12245 l12303 w12305 l12366; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12305 l12366; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12305 l12366; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 w12305 l12366; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12305 l12366; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 w12305 l12366; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12305 l12366; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
  ·
    have l12368 := L4 (0) (s 0 + q) (by clear * - hs12246; omega) (by clear * - hs12246; omega)
    have l12369 := L4 (0) (s 0 + q - 1) (by clear * - hs12246; omega) (by clear * - hs12246; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12244 w12245 l12368 l12369; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k3 k4 p1 p2 p3 p4 g1 g2 w12244 w12245 l12368 l12369; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k3 k4 p1 p2 p3 p4 g1 g2 w12244 w12245 l12368 l12369; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12244 w12245 l12368 l12369; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12244 w12245 l12368 l12369; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w12244 w12245 l12368 l12369; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12244 w12245 l12368 l12369; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k6 k8 p5 p6 p7 p8 p0 g5 g7 w12244 w12245 l12368 l12369; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w12244 w12245 l12368 l12369; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
  ·
    have l12370 := L6 (0) (s 0 + q) (by clear * - hs12246; omega) (by clear * - m6 hs12246; omega)
    have l12371 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs12246; omega) (by clear * - hs12246; omega)
    have A12372 := loc2t (s 6 + q)
    have w12373 := Wc (s 6) (s 6 + q) (by ring)
    have w12374 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs12375 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) ∨ s 6 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j7 p7 g7 hs12246 w12373 A12372; rcases A12372 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12372
    rcases hs12375 with hs12375 | hs12375 | hs12375
    ·
      have l12376 := L6 (0) (s 6 + q) (by clear * - hs12375; omega) (by clear * - hs12375; omega)
      have l12377 := L6 (0) (s 6 + q - 1) (by clear * - hs12375; omega) (by clear * - hs12375; omega)
      have A12378 := loc2t (s 1 + q)
      have w12379 := Wc (s 1) (s 1 + q) (by ring)
      have w12380 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs12381 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 hs12246 hs12375; omega
      clear A12378
      have l12382 := L6 (0) (s 1 + q) (by clear * - hs12381; omega) (by clear * - hs12381; omega)
      have l12383 := L6 (0) (s 1 + q - 1) (by clear * - hs12381; omega) (by clear * - hs12381; omega)
      have A12384 := loc2t (s 2 + q)
      have w12385 := Wc (s 2) (s 2 + q) (by ring)
      have w12386 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j1 j2 p1 p2 g1 g2 w12244 l12370 hs12375 hs12381 w12385 A12384; rcases A12384 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l12387 := L8 (0) (s 6 + q) (by clear * - hs12375; omega) (by clear * - hq1 hs12246; omega)
      have l12388 := L7 (0) (s 6 + q - 1) (by clear * - m7 hs12375; omega) (by clear * - hs12375; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12244 l12370 w12373 l12387; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 p0 g1 g2 g5 w12244 w12245 l12370 l12371 w12373 l12387; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 p0 g1 g2 g5 w12244 w12245 l12370 l12371 w12373 l12387; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12244 l12370 w12373 l12387; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12244 l12370 w12373 l12387; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 p0 g1 g2 g5 w12244 w12245 l12370 l12371 w12373 l12387; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12244 l12370 w12373 l12387; omega
      have e7 : v 7 = 1 := by clear * - j7 p6 p7 p0 g7 w12245 l12371 w12373 w12374 l12387 l12388; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12244 l12370 w12373 l12387; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
    ·
      have l12389 := L8 (0) (s 6 + q) (by clear * - hs12375; omega) (by clear * - hs12375; omega)
      have l12390 := L8 (0) (s 6 + q - 1) (by clear * - hs12375; omega) (by clear * - hs12375; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12244 l12370 w12373 l12389; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 p0 g1 g2 g5 w12244 w12245 l12370 l12371 w12373 l12389; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 p0 g1 g2 g5 w12244 w12245 l12370 l12371 w12373 l12389; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12244 l12370 w12373 l12389; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12244 l12370 w12373 l12389; omega
      have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 k3 k4 p1 p2 p3 p4 p5 p0 g1 g2 g5 w12244 w12245 l12370 l12371 w12373 l12389; omega
      have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12244 l12370 w12373 l12389; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w12244 l12370 w12373 l12389; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12244 l12370 w12373 l12389; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
  ·
    have l12391 := L6 (0) (s 0 + q) (by clear * - hs12246; omega) (by clear * - hs12246; omega)
    have l12392 := L6 (0) (s 0 + q - 1) (by clear * - hs12246; omega) (by clear * - hs12246; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12244 w12245 l12391 l12392; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k6 p1 p2 p3 p4 p5 p6 g1 g2 g5 w12244 w12245 l12391 l12392; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k6 p1 p2 p3 p4 p5 p6 g1 g2 g5 w12244 w12245 l12391 l12392; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12244 w12245 l12391 l12392; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12244 w12245 l12391 l12392; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k3 k4 k6 p1 p2 p3 p4 p5 p6 g1 g2 g5 w12244 w12245 l12391 l12392; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w12244 w12245 l12391 l12392; omega
    have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w12244 w12245 l12391 l12392; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w12244 w12245 l12391 l12392; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
  ·
    have l12393 := L8 (0) (s 0 + q) (by clear * - hs12246; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l12394 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs12246; omega) (by clear * - hs12246; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12244 l12393; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g7 w12244 w12245 l12393 l12394; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g7 w12244 w12245 l12393 l12394; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12244 l12393; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12244 l12393; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g7 w12244 w12245 l12393 l12394; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12244 l12393; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g7 w12244 w12245 l12393 l12394; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12244 l12393; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
  ·
    have l12395 := L8 (0) (s 0 + q) (by clear * - hs12246; omega) (by clear * - hs12246; omega)
    have l12396 := L8 (0) (s 0 + q - 1) (by clear * - hs12246; omega) (by clear * - hs12246; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12244 l12395; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 w12244 l12395; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 w12244 l12395; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12244 l12395; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12244 l12395; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 w12244 l12395; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w12244 l12395; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 w12244 l12395; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12244 l12395; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T39
theorem sub12397 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12398 := loc2t (s 0 + q)
  have w12399 := Wc (s 0) (s 0 + q) (by ring)
  have w12400 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs12401 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g7 g8 w12399 w12400 A12398; rcases A12398 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12398
  rcases hs12401 with hs12401 | hs12401 | hs12401
  ·
    have l12402 := L3 (0) (s 0 + q) (by clear * - hs12401; omega) (by clear * - m3 hs12401; omega)
    have l12403 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12401; omega) (by clear * - hs12401; omega)
    have A12404 := loc2t (s 3 + q)
    have w12405 := Wc (s 3) (s 3 + q) (by ring)
    have w12406 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12407 : s 3 + q = (s 6 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j4 j7 p1 p2 p3 p4 p7 p0 g1 g2 g4 g7 w12399 w12400 hs12401 l12402 l12403 w12405 w12406 A12404; rcases A12404 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12404
    have l12408 := L6 (0) (s 3 + q) (by clear * - hs12407; omega) (by clear * - m6 hs12407; omega)
    have l12409 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs12407; omega) (by clear * - hs12407; omega)
    have A12410 := loc2t (s 2 + q)
    have w12411 := Wc (s 2) (s 2 + q) (by ring)
    have w12412 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs12413 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - hA m0 m1 m2 m6 m7 m8 hlast j1 j2 j4 p1 p2 p4 g1 g2 g4 w12399 l12402 hs12407 w12411 w12412 A12410; rcases A12410 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12410
    have l12414 := L5 (0) (s 2 + q) (by clear * - hs12413; omega) (by clear * - hs12413; omega)
    have l12415 := L5 (0) (s 2 + q - 1) (by clear * - hs12413; omega) (by clear * - hs12413; omega)
    have A12416 := loc2t (s 6 + q)
    have w12417 := Wc (s 6) (s 6 + q) (by ring)
    have w12418 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs12419 : ((s 1 + 1 * K) < s 6 + q ∧ s 6 + q < (s 2 + 1 * K)) := by clear * - hA m1 m3 m4 m6 m7 m8 hlast j1 j2 j7 j8 p1 p2 p3 p6 p7 p8 p0 g1 g2 g7 g8 w12400 hs12401 l12403 w12406 hs12407 l12409 hs12413 w12417 w12418 A12416; rcases A12416 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12416
    have l12420 := L1 (1) (s 6 + q) (by clear * - hs12419; omega) (by clear * - hs12419; omega)
    have l12421 := L1 (1) (s 6 + q - 1) (by clear * - hs12419; omega) (by clear * - hs12419; omega)
    have A12422 := loc2t (s 4 + q)
    have w12423 := Wc (s 4) (s 4 + q) (by ring)
    have w12424 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12425 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - m3 m4 j1 j4 j7 j8 p1 p4 p7 p8 g1 g4 g7 g8 w12399 hs12401 l12402 hs12407 hs12413 w12417 hs12419 l12420 w12423 w12424 A12422; rcases A12422 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12422
    have l12426 := L0 (1) (s 4 + q) (by clear * - hs12425; omega) (by clear * - hs12425; omega)
    have l12427 := L0 (1) (s 4 + q - 1) (by clear * - hs12425; omega) (by clear * - hs12425; omega)
    have A12428 := loc2t (s 5 + q)
    have w12429 := Wc (s 5) (s 5 + q) (by ring)
    have w12430 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs12431 : s 5 + q = (s 1 + 1 * K) := by clear * - m4 m6 m7 m8 hlast j1 j2 j4 p1 p2 p3 p4 p5 g1 g2 g4 w12399 l12402 w12406 l12409 hs12413 hs12419 hs12425 w12429 w12430 A12428; rcases A12428 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12428
    have l12432 := L1 (1) (s 5 + q) (by clear * - hs12431; omega) (by clear * - hs12413 hs12419; omega)
    have l12433 := L0 (1) (s 5 + q - 1) (by clear * - m4 hs12425; omega) (by clear * - hs12431; omega)
    have A12434 := loc2t (s 1 + q)
    have w12435 := Wc (s 1) (s 1 + q) (by ring)
    have w12436 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs12437 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) := by clear * - m2 m6 m7 j1 j4 p1 p4 g1 g4 w12399 hs12401 l12402 hs12407 hs12419 hs12425 hs12431 w12435 A12434; rcases A12434 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12434
    have l12438 := L3 (0) (s 1 + q) (by clear * - hs12437; omega) (by clear * - hs12437; omega)
    have l12439 := L3 (0) (s 1 + q - 1) (by clear * - hs12437; omega) (by clear * - hs12437; omega)
    have A12440 := loc2u (s 0 - q)
    have w12441 := Wc (s 0 - q) (s 0) (by ring)
    have w12442 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - m2 m4 m6 m7 m8 hlast j1 j7 j8 p1 p7 p8 p0 g1 g7 g8 hs12407 w12417 hs12419 l12420 hs12425 w12441 w12442 A12440; rcases A12440 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12443 := L4 (0) (s 0 + q) (by clear * - hs12401; omega) (by clear * - m4 hs12401; omega)
    have l12444 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs12401; omega) (by clear * - hs12401; omega)
    have A12445 := loc2u (s 0 - q)
    have w12446 := Wc (s 0 - q) (s 0) (by ring)
    have w12447 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs12448 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 hA m0 m1 m2 m4 m5 j0 j2 j4 j5 j6 j7 j8 k4 k6 p2 p4 p5 p6 p7 p8 p0 g2 g5 g7 g8 w12400 hs12401 l12444 w12446 w12447 A12445; rcases A12445 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12445
    have l12449 := L6 (-1) (s 0 - q) (by clear * - hs12448; omega) (by clear * - m6 hs12448; omega)
    have l12450 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs12448; omega) (by clear * - hs12448; omega)
    have A12451 := loc2t (s 4 + q)
    have w12452 := Wc (s 4) (s 4 + q) (by ring)
    have w12453 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12454 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j7 j8 p4 p7 p8 p0 g7 g8 w12399 w12400 hs12401 l12443 l12444 w12446 hs12448 l12449 w12452 w12453 A12451; rcases A12451 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12451
    have l12455 := L7 (0) (s 4 + q) (by clear * - hs12454; omega) (by clear * - hs12454; omega)
    have l12456 := L7 (0) (s 4 + q - 1) (by clear * - hs12454; omega) (by clear * - hs12454; omega)
    have A12457 := loc2t (s 3 + q)
    have w12458 := Wc (s 3) (s 3 + q) (by ring)
    have w12459 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12460 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m8 hlast j1 j2 j4 j7 p1 p2 p3 p4 p7 g1 g2 g4 g7 w12399 hs12401 l12443 w12452 hs12454 l12455 w12458 w12459 A12457; rcases A12457 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12457
    have l12461 := L5 (0) (s 3 + q) (by clear * - hs12460; omega) (by clear * - hs12460; omega)
    have l12462 := L5 (0) (s 3 + q - 1) (by clear * - hs12460; omega) (by clear * - hs12460; omega)
    have A12463 := loc2t (s 6 + q)
    have w12464 := Wc (s 6) (s 6 + q) (by ring)
    have w12465 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs12466 : s 6 + q = (s 0 + 1 * K) := by clear * - hs12448; omega
    clear A12463
    have l12467 := L0 (1) (s 6 + q) (by clear * - hs12448; omega) (by clear * - m0 hs12448; omega)
    have l12468 := L8 (0) (s 6 + q - 1) (by clear * - m8 hlast hs12448; omega) (by clear * - hs12448; omega)
    have A12469 := loc2t (s 8 + q)
    have w12470 := Wc (s 8) (s 8 + q) (by ring)
    have w12471 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs12472 : ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) := by clear * - hA m8 hlast hs12401 hs12454 hs12460 hs12466; omega
    clear A12469
    have l12473 := L3 (1) (s 8 + q) (by clear * - hs12472; omega) (by clear * - hs12472; omega)
    have l12474 := L3 (1) (s 8 + q - 1) (by clear * - hs12472; omega) (by clear * - hs12472; omega)
    have A12475 := loc2u (s 2 - q)
    have w12476 := Wc (s 2 - q) (s 2) (by ring)
    have w12477 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 j1 j2 j7 p1 p2 p7 g1 g2 g7 w12399 hs12401 l12443 hs12448 w12452 hs12454 l12455 hs12460 w12476 A12475; rcases A12475 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12478 := L6 (0) (s 0 + q) (by clear * - hs12401; omega) (by clear * - m6 hs12401; omega)
    have l12479 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs12401; omega) (by clear * - hs12401; omega)
    have A12480 := loc2t (s 6 + q)
    have w12481 := Wc (s 6) (s 6 + q) (by ring)
    have w12482 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j7 j8 p6 p7 p8 p0 g7 g8 w12400 hs12401 l12479 w12481 w12482 A12480; rcases A12480 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub12483 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12484 := loc2t (s 0 + q)
  have w12485 := Wc (s 0) (s 0 + q) (by ring)
  have w12486 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs12487 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j7 j8 k3 k4 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g5 g7 g8 w12485 w12486 A12484; rcases A12484 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12484
  rcases hs12487 with hs12487 | hs12487 | hs12487 | hs12487 | hs12487 | hs12487
  ·
    have l12488 := L0 (0) (s 0 + q) (by clear * - hs12487; omega) (by clear * - hs12487; omega)
    have l12489 := L0 (0) (s 0 + q - 1) (by clear * - hs12487; omega) (by clear * - hs12487; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12486 l12489; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 w12486 l12489; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 w12486 l12489; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12486 l12489; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12486 l12489; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 w12486 l12489; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 w12486 l12489; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w12486 l12489; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w12486 l12489; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T40
  ·
    have l12490 := L3 (0) (s 0 + q) (by clear * - hs12487; omega) (by clear * - m3 hs12487; omega)
    have l12491 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12487; omega) (by clear * - hs12487; omega)
    have A12492 := loc2t (s 3 + q)
    have w12493 := Wc (s 3) (s 3 + q) (by ring)
    have w12494 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j4 j7 j8 p1 p2 p3 p4 p7 p8 p0 g1 g2 g4 g7 g8 w12485 w12486 hs12487 l12490 l12491 w12493 w12494 A12492; rcases A12492 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12495 := L4 (0) (s 0 + q) (by clear * - hs12487; omega) (by clear * - m4 hs12487; omega)
    have l12496 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs12487; omega) (by clear * - hs12487; omega)
    have A12497 := loc2t (s 4 + q)
    have w12498 := Wc (s 4) (s 4 + q) (by ring)
    have w12499 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12500 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) ∨ s 4 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 p0 g5 g6 g8 w12485 hs12487 l12495 w12498 A12497; rcases A12497 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12497
    rcases hs12500 with hs12500 | hs12500 | hs12500
    ·
      have l12501 := L4 (0) (s 4 + q) (by clear * - hs12500; omega) (by clear * - hs12500; omega)
      have l12502 := L4 (0) (s 4 + q - 1) (by clear * - hs12500; omega) (by clear * - hs12500; omega)
      have A12503 := loc2t (s 1 + q)
      have w12504 := Wc (s 1) (s 1 + q) (by ring)
      have w12505 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs12506 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs12487 hs12500; omega
      clear A12503
      have l12507 := L4 (0) (s 1 + q) (by clear * - hs12506; omega) (by clear * - hs12506; omega)
      have l12508 := L4 (0) (s 1 + q - 1) (by clear * - hs12506; omega) (by clear * - hs12506; omega)
      have A12509 := loc2t (s 2 + q)
      have w12510 := Wc (s 2) (s 2 + q) (by ring)
      have w12511 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w12485 hs12487 l12495 hs12500 w12510 A12509; rcases A12509 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l12512 := L8 (0) (s 4 + q) (by clear * - hs12500; omega) (by clear * - hq1 hs12487; omega)
      have l12513 := L7 (0) (s 4 + q - 1) (by clear * - m7 hs12500; omega) (by clear * - hs12500; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12485 l12495 w12498 l12512; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12485 w12486 l12495 l12496 w12498 l12512; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12485 w12486 l12495 l12496 w12498 l12512; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12485 l12495 w12498 l12512; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12485 l12495 w12498 l12512; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 k7 p4 p5 p6 p7 p0 g5 g6 w12485 w12486 l12495 l12496 w12498 w12499 l12512 l12513; omega
      have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 k7 p4 p5 p6 p7 p0 g5 g6 w12485 w12486 l12495 l12496 w12498 w12499 l12512 l12513; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w12485 l12495 w12498 l12512; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12485 l12495 w12498 l12512; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T40
    ·
      have l12514 := L8 (0) (s 4 + q) (by clear * - hs12500; omega) (by clear * - hs12500; omega)
      have l12515 := L8 (0) (s 4 + q - 1) (by clear * - hs12500; omega) (by clear * - hs12500; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12485 l12495 w12498 l12514; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12485 w12486 l12495 l12496 w12498 l12514; omega
      have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 k3 p1 p2 p3 p0 g1 g2 w12485 w12486 l12495 l12496 w12498 l12514; omega
      have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12485 l12495 w12498 l12514; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12485 l12495 w12498 l12514; omega
      have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k7 k8 p5 p6 p7 p8 p0 g5 g6 w12485 l12495 w12498 l12514; omega
      have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k7 k8 p5 p6 p7 p8 p0 g5 g6 w12485 l12495 w12498 l12514; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w12485 l12495 w12498 l12514; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12485 l12495 w12498 l12514; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T40
  ·
    have l12516 := L4 (0) (s 0 + q) (by clear * - hs12487; omega) (by clear * - hs12487; omega)
    have l12517 := L4 (0) (s 0 + q - 1) (by clear * - hs12487; omega) (by clear * - hs12487; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w12485 w12486 l12516 l12517; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k3 k4 p1 p2 p3 p4 g1 g2 w12485 w12486 l12516 l12517; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 k3 k4 p1 p2 p3 p4 g1 g2 w12485 w12486 l12516 l12517; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 g3 w12485 w12486 l12516 l12517; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w12485 w12486 l12516 l12517; omega
    have e5 : v 5 = 1 := by clear * - j0 j5 j6 j7 j8 k7 k8 p5 p6 p7 p8 p0 g5 g6 w12485 w12486 l12516 l12517; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k7 k8 p5 p6 p7 p8 p0 g5 g6 w12485 w12486 l12516 l12517; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w12485 w12486 l12516 l12517; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w12485 w12486 l12516 l12517; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T40
  ·
    have l12518 := L8 (0) (s 0 + q) (by clear * - hs12487; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l12519 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs12487; omega) (by clear * - hs12487; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12485 l12518; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g6 w12485 w12486 l12518 l12519; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g6 w12485 w12486 l12518 l12519; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12485 l12518; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12485 l12518; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g6 w12485 w12486 l12518 l12519; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g5 g6 w12485 w12486 l12518 l12519; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w12485 l12518; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12485 l12518; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T40
  ·
    have l12520 := L8 (0) (s 0 + q) (by clear * - hs12487; omega) (by clear * - hs12487; omega)
    have l12521 := L8 (0) (s 0 + q - 1) (by clear * - hs12487; omega) (by clear * - hs12487; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w12485 l12520; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 w12485 l12520; omega
    have e2 : v 2 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 w12485 l12520; omega
    have e3 : v 3 = -1 := by clear * - j0 k3 p0 g3 w12485 l12520; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w12485 l12520; omega
    have e5 : v 5 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 w12485 l12520; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 w12485 l12520; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w12485 l12520; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w12485 l12520; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T40
theorem sub12522 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12523 := loc2t (s 0 + q)
  have w12524 := Wc (s 0) (s 0 + q) (by ring)
  have w12525 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs12526 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 7 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g8 w12524 w12525 A12523; rcases A12523 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12523
  rcases hs12526 with hs12526 | hs12526 | hs12526
  ·
    have l12527 := L3 (0) (s 0 + q) (by clear * - hs12526; omega) (by clear * - m3 hs12526; omega)
    have l12528 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12526; omega) (by clear * - hs12526; omega)
    have A12529 := loc2t (s 3 + q)
    have w12530 := Wc (s 3) (s 3 + q) (by ring)
    have w12531 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12532 : s 3 + q = (s 7 + 0 * K) := by clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j4 j6 p1 p2 p3 p4 p6 p0 g1 g2 g4 g6 w12524 w12525 hs12526 l12527 l12528 w12530 w12531 A12529; rcases A12529 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12529
    have l12533 := L7 (0) (s 3 + q) (by clear * - hs12532; omega) (by clear * - m7 hs12532; omega)
    have l12534 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs12532; omega) (by clear * - hs12532; omega)
    have A12535 := loc2t (s 7 + q)
    have w12536 := Wc (s 7) (s 7 + q) (by ring)
    have w12537 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs12538 : ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 p1 p2 p3 p7 g1 g2 w12524 hs12526 l12527 w12530 w12531 hs12532 l12533 l12534 w12536 w12537 A12535; rcases A12535 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12535
    have l12539 := L1 (1) (s 7 + q) (by clear * - hs12538; omega) (by clear * - hs12538; omega)
    have l12540 := L1 (1) (s 7 + q - 1) (by clear * - hs12538; omega) (by clear * - hs12538; omega)
    have A12541 := loc2t (s 4 + q)
    have w12542 := Wc (s 4) (s 4 + q) (by ring)
    have w12543 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12544 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - m0 m2 m3 m4 m5 m6 m7 m8 hlast j1 j2 j4 p1 p2 p4 p0 g1 g2 g4 w12524 w12525 l12527 l12528 hs12532 w12536 hs12538 l12539 w12542 w12543 A12541; rcases A12541 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12541
    have l12545 := L0 (1) (s 4 + q) (by clear * - hs12544; omega) (by clear * - hs12544; omega)
    have l12546 := L0 (1) (s 4 + q - 1) (by clear * - hs12544; omega) (by clear * - hs12544; omega)
    have A12547 := loc2u (s 0 - q)
    have w12548 := Wc (s 0 - q) (s 0) (by ring)
    have w12549 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - m2 m4 m5 m7 m8 hlast j1 j2 p1 p2 g1 g2 w12525 l12528 hs12532 hs12538 hs12544 w12548 w12549 A12547; rcases A12547 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12550 := L4 (0) (s 0 + q) (by clear * - hs12526; omega) (by clear * - m4 hs12526; omega)
    have l12551 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs12526; omega) (by clear * - hs12526; omega)
    have A12552 := loc2u (s 0 - q)
    have w12553 := Wc (s 0 - q) (s 0) (by ring)
    have w12554 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs12555 : s 0 - q = (s 7 - 1 * K) := by clear * - hq1 hA m0 m1 m2 m4 m5 m6 j0 j2 j4 j5 j6 j7 j8 k4 k7 p2 p4 p5 p6 p7 p8 p0 g2 g5 g6 g8 w12525 hs12526 l12551 w12553 w12554 A12552; rcases A12552 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12552
    have l12556 := L7 (-1) (s 0 - q) (by clear * - hs12555; omega) (by clear * - m7 hs12555; omega)
    have l12557 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs12555; omega) (by clear * - hs12555; omega)
    have A12558 := loc2t (s 4 + q)
    have w12559 := Wc (s 4) (s 4 + q) (by ring)
    have w12560 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12561 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j5 j6 p5 p6 p0 g5 g6 hs12526 w12554 hs12555 l12557 w12559 A12558; rcases A12558 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12558
    have l12562 := L7 (0) (s 4 + q) (by clear * - hs12561; omega) (by clear * - hs12561; omega)
    have l12563 := L7 (0) (s 4 + q - 1) (by clear * - hs12561; omega) (by clear * - hs12561; omega)
    have A12564 := loc2t (s 7 + q)
    have w12565 := Wc (s 7) (s 7 + q) (by ring)
    have w12566 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs12567 : s 7 + q = (s 0 + 1 * K) := by clear * - hs12555; omega
    clear A12564
    have l12568 := L0 (1) (s 7 + q) (by clear * - hs12555; omega) (by clear * - m0 hs12555; omega)
    have l12569 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs12555; omega) (by clear * - hs12555; omega)
    have A12570 := loc2u (s 3 - q)
    have w12571 := Wc (s 3 - q) (s 3) (by ring)
    have w12572 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
    have hs12573 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 0 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j3 j4 p4 g3 g4 hs12526 hs12555 w12559 l12562 w12572 A12570; rcases A12570 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12570
    have l12574 := L8 (-1) (s 3 - q) (by clear * - hs12573; omega) (by clear * - hs12573; omega)
    have l12575 := L8 (-1) (s 3 - q - 1) (by clear * - hs12573; omega) (by clear * - hs12573; omega)
    have A12576 := loc2t (s 3 + q)
    have w12577 := Wc (s 3) (s 3 + q) (by ring)
    have w12578 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 hs12526 w12553 hs12555 l12556 hs12561 hs12573 w12578 A12576; rcases A12576 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12579 := L7 (0) (s 0 + q) (by clear * - hs12526; omega) (by clear * - m7 hs12526; omega)
    have l12580 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs12526; omega) (by clear * - hs12526; omega)
    have A12581 := loc2t (s 3 + q)
    have w12582 := Wc (s 3) (s 3 + q) (by ring)
    have w12583 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12584 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j2 p1 p2 p3 g1 g2 w12524 hs12526 l12579 w12583 A12581; rcases A12581 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12581
    have l12585 := L8 (0) (s 3 + q) (by clear * - hs12584; omega) (by clear * - hs12584; omega)
    have l12586 := L8 (0) (s 3 + q - 1) (by clear * - hs12584; omega) (by clear * - hs12584; omega)
    have A12587 := loc2t (s 4 + q)
    have w12588 := Wc (s 4) (s 4 + q) (by ring)
    have w12589 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j3 j4 p4 g3 g4 hs12526 w12583 hs12584 l12586 w12588 A12587; rcases A12587 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub12590 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12591 := loc2t (s 0 + q)
  have w12592 := Wc (s 0) (s 0 + q) (by ring)
  have w12593 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs12594 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g7 w12592 w12593 A12591; rcases A12591 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12591
  rcases hs12594 with hs12594 | hs12594
  ·
    have l12595 := L3 (0) (s 0 + q) (by clear * - hs12594; omega) (by clear * - m3 hs12594; omega)
    have l12596 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12594; omega) (by clear * - hs12594; omega)
    have A12597 := loc2t (s 3 + q)
    have w12598 := Wc (s 3) (s 3 + q) (by ring)
    have w12599 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j4 j6 j8 p1 p2 p3 p4 p6 p8 p0 g1 g2 g4 g6 g8 w12592 w12593 hs12594 l12595 l12596 w12598 w12599 A12597; rcases A12597 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12600 := L4 (0) (s 0 + q) (by clear * - hs12594; omega) (by clear * - m4 hs12594; omega)
    have l12601 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs12594; omega) (by clear * - hs12594; omega)
    have A12602 := loc2t (s 4 + q)
    have w12603 := Wc (s 4) (s 4 + q) (by ring)
    have w12604 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs12605 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j5 j6 j7 j8 k8 p5 p6 p7 p8 p0 g5 g6 g7 w12592 hs12594 l12600 w12603 A12602; rcases A12602 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12602
    have l12606 := L4 (0) (s 4 + q) (by clear * - hs12605; omega) (by clear * - hs12605; omega)
    have l12607 := L4 (0) (s 4 + q - 1) (by clear * - hs12605; omega) (by clear * - hs12605; omega)
    have A12608 := loc2t (s 1 + q)
    have w12609 := Wc (s 1) (s 1 + q) (by ring)
    have w12610 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs12611 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 hs12594 hs12605; omega
    clear A12608
    have l12612 := L4 (0) (s 1 + q) (by clear * - hs12611; omega) (by clear * - hs12611; omega)
    have l12613 := L4 (0) (s 1 + q - 1) (by clear * - hs12611; omega) (by clear * - hs12611; omega)
    have A12614 := loc2t (s 2 + q)
    have w12615 := Wc (s 2) (s 2 + q) (by ring)
    have w12616 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j1 j2 p1 p2 g1 g2 w12592 hs12594 l12600 hs12605 w12615 A12614; rcases A12614 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub12617 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12618 := loc2t (s 0 + q)
  have w12619 := Wc (s 0) (s 0 + q) (by ring)
  have w12620 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs12621 : s 0 + q = (s 3 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 j8 k3 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g7 g8 w12619 w12620 A12618; rcases A12618 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12618
  rcases hs12621 with hs12621 | hs12621
  ·
    have l12622 := L3 (0) (s 0 + q) (by clear * - hs12621; omega) (by clear * - m3 hs12621; omega)
    have l12623 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12621; omega) (by clear * - hs12621; omega)
    have A12624 := loc2t (s 3 + q)
    have w12625 := Wc (s 3) (s 3 + q) (by ring)
    have w12626 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 hA m3 m4 m5 m6 m7 j1 j2 j4 j6 j7 p1 p2 p3 p4 p6 p7 p0 g1 g2 g4 g6 g7 w12619 w12620 hs12621 l12622 l12623 w12625 w12626 A12624; rcases A12624 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12627 := L4 (0) (s 0 + q) (by clear * - hs12621; omega) (by clear * - m4 hs12621; omega)
    have l12628 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs12621; omega) (by clear * - hs12621; omega)
    have A12629 := loc2t (s 3 + q)
    have w12630 := Wc (s 3) (s 3 + q) (by ring)
    have w12631 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs12632 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 j3 j5 j6 j7 j8 p5 p6 p7 p8 p0 g3 g5 g6 g7 g8 w12620 hs12621 l12628 w12631 A12629; rcases A12629 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12629
    have l12633 := L8 (0) (s 3 + q) (by clear * - hs12632; omega) (by clear * - hs12632; omega)
    have l12634 := L8 (0) (s 3 + q - 1) (by clear * - hs12632; omega) (by clear * - hs12632; omega)
    have A12635 := loc2t (s 4 + q)
    have w12636 := Wc (s 4) (s 4 + q) (by ring)
    have w12637 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j5 j6 j7 j8 p5 p6 p7 p8 g5 g6 g7 g8 hs12621 hs12632 w12636 A12635; rcases A12635 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub12638 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : 1 ≤ v 2)
    (g3 : v 3 ≤ -1)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A12639 := loc2t (s 1 + q)
  have w12640 := Wc (s 1) (s 1 + q) (by ring)
  have w12641 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs12642 : ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j7 j8 k3 p1 p2 p3 p5 p6 p7 p8 p0 g0 g1 g2 g5 g6 g7 g8 w12640 w12641 A12639; rcases A12639 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A12639
  rcases hs12642 with hs12642 | hs12642
  ·
    have l12643 := L3 (0) (s 1 + q) (by clear * - hs12642; omega) (by clear * - hs12642; omega)
    have l12644 := L3 (0) (s 1 + q - 1) (by clear * - hs12642; omega) (by clear * - hs12642; omega)
    have A12645 := loc2t (s 0 + q)
    have w12646 := Wc (s 0) (s 0 + q) (by ring)
    have w12647 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs12648 : s 0 + q = (s 3 + 0 * K) := by clear * - m0 m1 m2 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 k3 p2 p3 g1 g2 w12641 hs12642 l12644 w12646 w12647 A12645; rcases A12645 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12645
    have l12649 := L3 (0) (s 0 + q) (by clear * - hs12648; omega) (by clear * - m0 hs12642; omega)
    have l12650 := L2 (0) (s 0 + q - 1) (by clear * - m2 hs12648; omega) (by clear * - hs12648; omega)
    have A12651 := loc2t (s 2 + q)
    have w12652 := Wc (s 2) (s 2 + q) (by ring)
    have w12653 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs12654 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m4 m5 m6 j1 j2 j5 j6 j7 j8 p2 p5 p6 p7 p8 p0 g1 g2 g5 g6 g7 g8 w12641 hs12642 l12644 w12647 hs12648 l12650 w12652 w12653 A12651; rcases A12651 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A12651
    have l12655 := L8 (0) (s 2 + q) (by clear * - hs12654; omega) (by clear * - hs12654; omega)
    have l12656 := L8 (0) (s 2 + q - 1) (by clear * - hs12654; omega) (by clear * - hs12654; omega)
    have A12657 := loc2t (s 3 + q)
    have w12658 := Wc (s 3) (s 3 + q) (by ring)
    have w12659 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m4 m5 m6 m7 j1 j2 p2 p3 g1 g2 w12641 hs12642 l12644 hs12648 hs12654 w12658 w12659 A12657; rcases A12657 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l12660 := L8 (0) (s 1 + q) (by clear * - hs12642; omega) (by clear * - hs12642; omega)
    have l12661 := L8 (0) (s 1 + q - 1) (by clear * - hs12642; omega) (by clear * - hs12642; omega)
    have A12662 := loc2t (s 2 + q)
    have w12663 := Wc (s 2) (s 2 + q) (by ring)
    have w12664 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 j1 j2 p1 p2 g1 g2 w12641 hs12642 l12661 w12663 A12662; rcases A12662 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
