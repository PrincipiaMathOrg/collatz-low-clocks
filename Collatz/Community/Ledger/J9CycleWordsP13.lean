import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 13

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+--+-+, -+-+--++-, -+-+--+++, -+-+-+--- of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub8137 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8109 : s 0 + q = (s 2 + 0 * K))
    (hs8118 : s 2 - q = (s 0 + 0 * K))
    (hs8125 : s 8 + q = (s 1 + 1 * K))
    (hs8134 : s 1 - q = (s 8 - 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8107 := Wc (s 0) (s 0 + q) (by ring)
  have w8108 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8112 := L2 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - m2 hs8109; omega)
  have l8113 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8109; omega) (by clear * - hs8109; omega)
  have w8116 := Wc (s 2 - q) (s 2) (by ring)
  have w8117 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l8119 := L0 (0) (s 2 - q) (by clear * - hs8109; omega) (by clear * - m0 hs8109; omega)
  have l8120 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8109; omega) (by clear * - hs8109; omega)
  have w8123 := Wc (s 8) (s 8 + q) (by ring)
  have w8124 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l8128 := L1 (1) (s 8 + q) (by clear * - hs8125; omega) (by clear * - m8 hlast hs8109; omega)
  have l8129 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs8125; omega) (by clear * - hs8125; omega)
  have w8132 := Wc (s 1 - q) (s 1) (by ring)
  have w8133 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have l8135 := L8 (-1) (s 1 - q) (by clear * - hs8125; omega) (by clear * - m8 hlast hs8125; omega)
  have l8136 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs8125; omega) (by clear * - hs8125; omega)
  have A8138 := loc2t (s 7 + q)
  have w8139 := Wc (s 7) (s 7 + q) (by ring)
  have w8140 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs8141 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) ∨ s 7 + q = (s 0 + 1 * K) ∨ ((s 0 + 1 * K) < s 7 + q ∧ s 7 + q < (s 1 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 j8 p8 g8 hs8109 hs8125 w8139 A8138; rcases A8138 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8138
  rcases hs8141 with hs8141 | hs8141 | hs8141
  ·
    have l8142 := L7 (0) (s 7 + q) (by clear * - hs8141; omega) (by clear * - hs8141; omega)
    have l8143 := L7 (0) (s 7 + q - 1) (by clear * - hs8141; omega) (by clear * - hs8141; omega)
    have A8144 := loc2t (s 1 + q)
    have w8145 := Wc (s 1) (s 1 + q) (by ring)
    have w8146 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs8147 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m8 hlast hs8109 hs8125 hs8141; omega
    clear A8144
    have l8148 := L7 (0) (s 1 + q) (by clear * - hs8147; omega) (by clear * - hs8147; omega)
    have l8149 := L7 (0) (s 1 + q - 1) (by clear * - hs8147; omega) (by clear * - hs8147; omega)
    have A8150 := loc2t (s 2 + q)
    have w8151 := Wc (s 2) (s 2 + q) (by ring)
    have w8152 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8153 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 hs8125 hs8141; omega
    clear A8150
    have l8154 := L7 (0) (s 2 + q) (by clear * - hs8153; omega) (by clear * - hs8153; omega)
    have l8155 := L7 (0) (s 2 + q - 1) (by clear * - hs8153; omega) (by clear * - hs8153; omega)
    have A8156 := loc2t (s 3 + q)
    have w8157 := Wc (s 3) (s 3 + q) (by ring)
    have w8158 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8159 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 hs8125 hs8141; omega
    clear A8156
    have l8160 := L7 (0) (s 3 + q) (by clear * - hs8159; omega) (by clear * - hs8159; omega)
    have l8161 := L7 (0) (s 3 + q - 1) (by clear * - hs8159; omega) (by clear * - hs8159; omega)
    have A8162 := loc2t (s 4 + q)
    have w8163 := Wc (s 4) (s 4 + q) (by ring)
    have w8164 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs8165 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 hs8141 hs8147; omega
    clear A8162
    have l8166 := L7 (0) (s 4 + q) (by clear * - hs8165; omega) (by clear * - hs8165; omega)
    have l8167 := L7 (0) (s 4 + q - 1) (by clear * - hs8165; omega) (by clear * - hs8165; omega)
    have A8168 := loc2t (s 5 + q)
    have w8169 := Wc (s 5) (s 5 + q) (by ring)
    have w8170 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m5 m6 m8 hlast j4 j5 p4 p5 g4 g5 hs8125 hs8141 w8157 l8160 w8169 A8168; rcases A8168 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8171 := L0 (1) (s 7 + q) (by clear * - hs8141; omega) (by clear * - m7 hs8125; omega)
    have l8172 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs8141; omega) (by clear * - hs8141; omega)
    have A8173 := loc2t (s 2 + q)
    have w8174 := Wc (s 2) (s 2 + q) (by ring)
    have w8175 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8176 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j2 j8 p8 g2 g8 hs8109 hs8141 w8174 w8175 A8173; rcases A8173 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8173
    rcases hs8176 with hs8176 | hs8176
    ·
      have l8177 := L7 (0) (s 2 + q) (by clear * - hs8176; omega) (by clear * - hs8176; omega)
      have l8178 := L7 (0) (s 2 + q - 1) (by clear * - hs8176; omega) (by clear * - hs8176; omega)
      have A8179 := loc2t (s 1 + q)
      have w8180 := Wc (s 1) (s 1 + q) (by ring)
      have w8181 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
      have hs8182 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j1 j7 p2 p7 g1 g7 hs8109 hs8134 hs8141 w8175 hs8176 l8178 w8181 A8179; rcases A8179 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A8179
      have l8183 := L7 (0) (s 1 + q) (by clear * - hs8182; omega) (by clear * - hs8182; omega)
      have l8184 := L7 (0) (s 1 + q - 1) (by clear * - hs8182; omega) (by clear * - hs8182; omega)
      have A8185 := loc2u (s 0 - q)
      have w8186 := Wc (s 0 - q) (s 0) (by ring)
      have w8187 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
      have hs8188 : s 0 - q = (s 7 - 1 * K) := by clear * - hs8141; omega
      clear A8185
      have l8189 := L7 (-1) (s 0 - q) (by clear * - hs8141; omega) (by clear * - hs8141 hs8176; omega)
      have l8190 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs8188; omega) (by clear * - hs8141; omega)
      have A8191 := loc2u (s 3 - q)
      have w8192 := Wc (s 3 - q) (s 3) (by ring)
      have w8193 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - m2 m3 m4 m5 m6 m8 hlast j1 j3 p1 p2 p3 g1 g3 hs8109 w8174 w8175 hs8176 l8177 l8178 hs8182 w8192 A8191; rcases A8191 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l8194 := L8 (0) (s 2 + q) (by clear * - hs8176; omega) (by clear * - hs8176; omega)
      have l8195 := L8 (0) (s 2 + q - 1) (by clear * - hs8176; omega) (by clear * - hs8176; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8107 l8112 w8174 l8194; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w8107 w8108 l8112 l8113 w8174 l8194; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8107 l8112 w8174 l8194; omega
      have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w8107 l8112 w8174 l8194; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8107 l8112 w8174 l8194; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8107 l8112 w8174 l8194; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w8107 l8112 w8174 l8194; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8107 l8112 w8174 l8194; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w8107 l8112 w8124 l8129 w8174 l8194; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
  ·
    have l8196 := L0 (1) (s 7 + q) (by clear * - hs8141; omega) (by clear * - hs8141; omega)
    have l8197 := L0 (1) (s 7 + q - 1) (by clear * - hs8141; omega) (by clear * - hs8141; omega)
    have A8198 := loc2u (s 8 - q)
    have w8199 := Wc (s 8 - q) (s 8) (by ring)
    have w8200 := Wc (s 8 - q - 1) (s 8 - 1) (by ring)
    have hs8201 : ((s 2 + 0 * K) < s 8 - q ∧ s 8 - q < (s 3 + 0 * K)) ∨ s 8 - q = (s 3 + 0 * K) ∨ ((s 4 + 0 * K) < s 8 - q ∧ s 8 - q < (s 5 + 0 * K)) ∨ s 8 - q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 8 - q ∧ s 8 - q < (s 7 + 0 * K)) := by clear * - hq1 m3 m4 m5 m6 m8 hlast j0 j1 j2 j3 j4 j6 j7 k2 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g3 g4 g6 g7 hs8125 w8140 hs8141 l8197 w8199 w8200 A8198; rcases A8198 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8198
    rcases hs8201 with hs8201 | hs8201 | hs8201 | hs8201 | hs8201
    ·
      have l8202 := L2 (0) (s 8 - q) (by clear * - hs8201; omega) (by clear * - hs8201; omega)
      have l8203 := L2 (0) (s 8 - q - 1) (by clear * - hs8201; omega) (by clear * - hs8201; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8107 l8112 w8199 l8202; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w8107 w8108 l8112 l8113 w8199 l8202; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8107 l8112 w8199 l8202; omega
      have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 k4 k5 p3 p4 p5 p6 p7 p0 g3 g6 w8107 l8112 w8140 l8197 w8199 l8202; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8107 l8112 w8199 l8202; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8107 l8112 w8199 l8202; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 k4 k5 p3 p4 p5 p6 p7 p0 g3 g6 w8107 l8112 w8140 l8197 w8199 l8202; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8107 l8112 w8199 l8202; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w8107 l8112 w8124 l8129 w8199 l8202; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
    ·
      have l8204 := L3 (0) (s 8 - q) (by clear * - hs8201; omega) (by clear * - m3 hs8201; omega)
      have l8205 := L2 (0) (s 8 - q - 1) (by clear * - m2 hs8201; omega) (by clear * - hs8201; omega)
      have A8206 := loc2t (s 3 + q)
      have w8207 := Wc (s 3) (s 3 + q) (by ring)
      have w8208 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
      have hs8209 : s 3 + q = (s 8 + 0 * K) := by clear * - hs8201; omega
      clear A8206
      have l8210 := L8 (0) (s 3 + q) (by clear * - hs8201; omega) (by clear * - m8 hlast hs8201; omega)
      have l8211 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs8201; omega) (by clear * - hs8201; omega)
      have A8212 := loc2t (s 6 + q)
      have w8213 := Wc (s 6) (s 6 + q) (by ring)
      have w8214 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs8215 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m2 m3 m4 m5 m6 m7 j4 j5 p4 p5 p6 g4 g5 hs8109 hs8125 w8199 hs8201 l8204 w8214 A8212; rcases A8212 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A8212
      have l8216 := L0 (1) (s 6 + q) (by clear * - hs8215; omega) (by clear * - hs8215; omega)
      have l8217 := L0 (1) (s 6 + q - 1) (by clear * - hs8215; omega) (by clear * - hs8215; omega)
      have A8218 := loc2u (s 3 - q)
      have w8219 := Wc (s 3 - q) (s 3) (by ring)
      have w8220 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - hA m2 m3 m4 m5 m6 m7 m8 hlast j4 j5 p4 p5 p6 g4 g5 hs8109 hs8125 hs8201 w8214 l8217 w8219 A8218; rcases A8218 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l8221 := L4 (0) (s 8 - q) (by clear * - hs8201; omega) (by clear * - hs8201; omega)
      have l8222 := L4 (0) (s 8 - q - 1) (by clear * - hs8201; omega) (by clear * - hs8201; omega)
      have e0 : v 0 = -1 := by clear * - j0 j7 p8 p0 g0 g7 w8140 l8197 w8199 w8200 l8221 l8222; omega
      have e1 : v 1 = 1 := by clear * - j1 j7 p1 p8 p0 g1 g7 w8108 l8113 w8140 l8197 w8199 w8200 l8221 l8222; omega
      have e2 : v 2 = -1 := by clear * - j0 j7 k2 p8 p0 g2 g7 w8140 l8197 w8199 w8200 l8221 l8222; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j7 k2 k4 p1 p2 p3 p4 p8 p0 g1 g3 g7 w8140 l8197 w8199 w8200 l8221 l8222; omega
      have e4 : v 4 = -1 := by clear * - j0 j7 k4 p8 p0 g4 g7 w8140 l8197 w8199 w8200 l8221 l8222; omega
      have e5 : v 5 = -1 := by clear * - j0 j7 k5 p8 p0 g5 g7 w8140 l8197 w8199 w8200 l8221 l8222; omega
      have e6 : v 6 = 1 := by clear * - j0 j5 j6 k5 p5 p6 p7 p0 g6 w8140 l8197 w8199 l8221; omega
      have e7 : v 7 = -1 := by clear * - j7 p8 g7 w8124 l8129 w8140 l8197; omega
      have e8 : v 8 = 1 := by clear * - j8 g8 w8199 w8200 l8221 l8222; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
    ·
      have l8223 := L6 (0) (s 8 - q) (by clear * - hs8201; omega) (by clear * - m8 hlast hs8141; omega)
      have l8224 := L5 (0) (s 8 - q - 1) (by clear * - m5 hs8201; omega) (by clear * - hs8201; omega)
      have e0 : v 0 = -1 := by clear * - j0 p7 p0 g0 w8140 l8197 w8199 l8223; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p7 p0 g1 w8108 l8113 w8140 l8197 w8199 l8223; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p7 p0 g2 w8140 l8197 w8199 l8223; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 w8140 l8197 w8199 l8223; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p7 p0 g4 w8140 l8197 w8199 l8223; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p7 p0 g5 w8140 l8197 w8199 l8223; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 p7 g6 w8124 l8129 w8140 l8197 w8200 l8224; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p7 p0 g7 w8140 l8197 w8199 l8223; omega
      have e8 : v 8 = 1 := by clear * - j8 p7 g8 w8124 l8129 w8140 l8197 w8199 l8223; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
    ·
      have l8225 := L6 (0) (s 8 - q) (by clear * - hs8201; omega) (by clear * - hs8201; omega)
      have l8226 := L6 (0) (s 8 - q - 1) (by clear * - hs8201; omega) (by clear * - hs8201; omega)
      have e0 : v 0 = -1 := by clear * - j0 p7 p0 g0 w8140 l8197 w8199 l8225; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p7 p0 g1 w8108 l8113 w8140 l8197 w8199 l8225; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p7 p0 g2 w8140 l8197 w8199 l8225; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 w8140 l8197 w8199 l8225; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p7 p0 g4 w8140 l8197 w8199 l8225; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p7 p0 g5 w8140 l8197 w8199 l8225; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 w8140 l8197 w8199 l8225; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p7 p0 g7 w8140 l8197 w8199 l8225; omega
      have e8 : v 8 = 1 := by clear * - j8 p7 g8 w8124 l8129 w8140 l8197 w8199 l8225; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30

theorem sub8130 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8109 : s 0 + q = (s 2 + 0 * K))
    (hs8118 : s 2 - q = (s 0 + 0 * K))
    (hs8125 : s 8 + q = (s 1 + 1 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8107 := Wc (s 0) (s 0 + q) (by ring)
  have w8108 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8112 := L2 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - m2 hs8109; omega)
  have l8113 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8109; omega) (by clear * - hs8109; omega)
  have w8116 := Wc (s 2 - q) (s 2) (by ring)
  have w8117 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l8119 := L0 (0) (s 2 - q) (by clear * - hs8109; omega) (by clear * - m0 hs8109; omega)
  have l8120 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8109; omega) (by clear * - hs8109; omega)
  have w8123 := Wc (s 8) (s 8 + q) (by ring)
  have w8124 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l8128 := L1 (1) (s 8 + q) (by clear * - hs8125; omega) (by clear * - m8 hlast hs8109; omega)
  have l8129 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs8125; omega) (by clear * - hs8125; omega)
  have A8131 := loc2u (s 1 - q)
  have w8132 := Wc (s 1 - q) (s 1) (by ring)
  have w8133 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
  have hs8134 : s 1 - q = (s 8 - 1 * K) := by clear * - hs8125; omega
  clear A8131
  have l8135 := L8 (-1) (s 1 - q) (by clear * - hs8125; omega) (by clear * - m8 hlast hs8125; omega)
  have l8136 := L7 (-1) (s 1 - q - 1) (by clear * - m7 hs8125; omega) (by clear * - hs8125; omega)
  exact sub8137 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8109 hs8118 hs8125 hs8134

theorem sub8229 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8109 : s 0 + q = (s 2 + 0 * K))
    (hs8118 : s 2 - q = (s 0 + 0 * K))
    (hs8125 : ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8107 := Wc (s 0) (s 0 + q) (by ring)
  have w8108 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8112 := L2 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - m2 hs8109; omega)
  have l8113 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8109; omega) (by clear * - hs8109; omega)
  have w8116 := Wc (s 2 - q) (s 2) (by ring)
  have w8117 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l8119 := L0 (0) (s 2 - q) (by clear * - hs8109; omega) (by clear * - m0 hs8109; omega)
  have l8120 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8109; omega) (by clear * - hs8109; omega)
  have w8123 := Wc (s 8) (s 8 + q) (by ring)
  have w8124 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have l8227 := L1 (1) (s 8 + q) (by clear * - hs8125; omega) (by clear * - hs8125; omega)
  have l8228 := L1 (1) (s 8 + q - 1) (by clear * - hs8125; omega) (by clear * - hs8125; omega)
  have A8230 := loc2t (s 7 + q)
  have w8231 := Wc (s 7) (s 7 + q) (by ring)
  have w8232 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs8233 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) ∨ s 7 + q = (s 0 + 1 * K) ∨ ((s 1 + 1 * K) < s 7 + q ∧ s 7 + q < (s 2 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 j1 j7 j8 p1 p8 g1 g7 g8 hs8109 w8124 hs8125 l8228 w8231 w8232 A8230; rcases A8230 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8230
  rcases hs8233 with hs8233 | hs8233 | hs8233
  ·
    have l8234 := L7 (0) (s 7 + q) (by clear * - hs8233; omega) (by clear * - hs8233; omega)
    have l8235 := L7 (0) (s 7 + q - 1) (by clear * - hs8233; omega) (by clear * - hs8233; omega)
    have A8236 := loc2t (s 2 + q)
    have w8237 := Wc (s 2) (s 2 + q) (by ring)
    have w8238 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8239 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 hs8125 hs8233; omega
    clear A8236
    have l8240 := L7 (0) (s 2 + q) (by clear * - hs8239; omega) (by clear * - hs8239; omega)
    have l8241 := L7 (0) (s 2 + q - 1) (by clear * - hs8239; omega) (by clear * - hs8239; omega)
    have A8242 := loc2t (s 3 + q)
    have w8243 := Wc (s 3) (s 3 + q) (by ring)
    have w8244 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8245 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 hs8125 hs8233; omega
    clear A8242
    have l8246 := L7 (0) (s 3 + q) (by clear * - hs8245; omega) (by clear * - hs8245; omega)
    have l8247 := L7 (0) (s 3 + q - 1) (by clear * - hs8245; omega) (by clear * - hs8245; omega)
    have A8248 := loc2t (s 4 + q)
    have w8249 := Wc (s 4) (s 4 + q) (by ring)
    have w8250 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs8251 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 hs8125 hs8233; omega
    clear A8248
    have l8252 := L7 (0) (s 4 + q) (by clear * - hs8251; omega) (by clear * - hs8251; omega)
    have l8253 := L7 (0) (s 4 + q - 1) (by clear * - hs8251; omega) (by clear * - hs8251; omega)
    have A8254 := loc2t (s 5 + q)
    have w8255 := Wc (s 5) (s 5 + q) (by ring)
    have w8256 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m2 m3 m4 m5 m6 j2 j4 j5 p2 p4 p5 g2 g4 g5 hs8109 hs8125 hs8233 w8237 l8240 w8243 l8246 w8255 A8254; rcases A8254 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8257 := L0 (1) (s 7 + q) (by clear * - hs8233; omega) (by clear * - m0 hs8233; omega)
    have l8258 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs8233; omega) (by clear * - hs8233; omega)
    have A8259 := loc2t (s 2 + q)
    have w8260 := Wc (s 2) (s 2 + q) (by ring)
    have w8261 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8262 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 m6 j1 j8 p1 g1 g8 w8107 hs8109 l8112 w8124 hs8125 l8228 hs8233 w8260 A8259; rcases A8259 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8259
    have l8263 := L7 (0) (s 2 + q) (by clear * - hs8262; omega) (by clear * - hs8262; omega)
    have l8264 := L7 (0) (s 2 + q - 1) (by clear * - hs8262; omega) (by clear * - hs8262; omega)
    have A8265 := loc2u (s 0 - q)
    have w8266 := Wc (s 0 - q) (s 0) (by ring)
    have w8267 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs8268 : s 0 - q = (s 7 - 1 * K) := by clear * - hs8233; omega
    clear A8265
    have l8269 := L7 (-1) (s 0 - q) (by clear * - hs8233; omega) (by clear * - m0 hs8125; omega)
    have l8270 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs8233; omega) (by clear * - hs8233; omega)
    have A8271 := loc2u (s 1 - q)
    have w8272 := Wc (s 1 - q) (s 1) (by ring)
    have w8273 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs8274 : ((s 7 - 1 * K) < s 1 - q ∧ s 1 - q < (s 8 - 1 * K)) := by clear * - m0 hs8125 hs8233; omega
    clear A8271
    have l8275 := L7 (-1) (s 1 - q) (by clear * - hs8274; omega) (by clear * - hs8125; omega)
    have l8276 := L7 (-1) (s 1 - q - 1) (by clear * - hs8274; omega) (by clear * - hs8125; omega)
    have A8277 := loc2u (s 4 - q)
    have w8278 := Wc (s 4 - q) (s 4) (by ring)
    have w8279 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
    have hs8280 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - m2 m3 m4 m5 m6 j1 j3 p1 p3 p4 p8 g1 g3 hs8109 w8124 hs8125 l8228 w8260 hs8262 l8263 w8279 A8277; rcases A8277 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8277
    have l8281 := L1 (0) (s 4 - q) (by clear * - hs8280; omega) (by clear * - hs8280; omega)
    have l8282 := L1 (0) (s 4 - q - 1) (by clear * - hs8280; omega) (by clear * - hs8280; omega)
    have A8283 := loc2t (s 4 + q)
    have w8284 := Wc (s 4) (s 4 + q) (by ring)
    have w8285 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs8286 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hA m0 m2 m3 m4 m5 m6 j4 j8 g4 g8 w8124 hs8125 l8228 hs8233 w8279 hs8280 l8282 w8284 A8283; rcases A8283 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8283
    have l8287 := L7 (0) (s 4 + q) (by clear * - hs8286; omega) (by clear * - hs8286; omega)
    have l8288 := L7 (0) (s 4 + q - 1) (by clear * - hs8286; omega) (by clear * - hs8286; omega)
    have A8289 := loc2t (s 3 + q)
    have w8290 := Wc (s 3) (s 3 + q) (by ring)
    have w8291 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8292 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hA m0 m2 m3 hs8125 hs8233 hs8280 hs8286; omega
    clear A8289
    have l8293 := L7 (0) (s 3 + q) (by clear * - hs8292; omega) (by clear * - hs8292; omega)
    have l8294 := L7 (0) (s 3 + q - 1) (by clear * - hs8292; omega) (by clear * - hs8292; omega)
    have A8295 := loc2t (s 5 + q)
    have w8296 := Wc (s 5) (s 5 + q) (by ring)
    have w8297 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m2 m3 m4 m5 m6 j4 j5 j8 p5 p8 g4 g5 g8 w8124 l8228 hs8233 hs8274 w8279 hs8280 l8282 w8296 A8295; rcases A8295 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8298 := L1 (1) (s 7 + q) (by clear * - hs8233; omega) (by clear * - hs8233; omega)
    have l8299 := L1 (1) (s 7 + q - 1) (by clear * - hs8233; omega) (by clear * - hs8233; omega)
    have A8300 := loc2u (s 0 - q)
    have w8301 := Wc (s 0 - q) (s 0) (by ring)
    have w8302 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs8303 : s 0 - q = (s 4 - 1 * K) ∨ s 0 - q = (s 5 - 1 * K) := by clear * - hq1 m0 m2 m3 m4 m5 j1 j7 j8 p1 p7 p8 p0 g1 g7 g8 w8107 hs8109 l8112 w8124 l8228 hs8233 w8301 w8302 A8300; rcases A8300 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8300
    rcases hs8303 with hs8303 | hs8303
    ·
      have l8304 := L4 (-1) (s 0 - q) (by clear * - hs8303; omega) (by clear * - m4 hs8303; omega)
      have l8305 := L3 (-1) (s 0 - q - 1) (by clear * - m3 hs8303; omega) (by clear * - hs8303; omega)
      have A8306 := loc2t (s 4 + q)
      have w8307 := Wc (s 4) (s 4 + q) (by ring)
      have w8308 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs8309 : s 4 + q = (s 0 + 1 * K) := by clear * - hs8303; omega
      clear A8306
      have l8310 := L0 (1) (s 4 + q) (by clear * - hs8303; omega) (by clear * - m0 hs8303; omega)
      have l8311 := L8 (0) (s 4 + q - 1) (by clear * - m8 hlast hs8303; omega) (by clear * - hs8309; omega)
      have A8312 := loc2t (s 5 + q)
      have w8313 := Wc (s 5) (s 5 + q) (by ring)
      have w8314 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs8315 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - m2 m3 m4 m5 m6 m7 m8 hlast j1 j5 p1 p5 g1 g5 hs8233 w8301 hs8303 l8304 w8313 A8312; rcases A8312 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A8312
      have l8316 := L0 (1) (s 5 + q) (by clear * - hs8315; omega) (by clear * - hs8315; omega)
      have l8317 := L0 (1) (s 5 + q - 1) (by clear * - hs8315; omega) (by clear * - hs8315; omega)
      have A8318 := loc2t (s 6 + q)
      have w8319 := Wc (s 6) (s 6 + q) (by ring)
      have w8320 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs8321 : s 6 + q = (s 1 + 1 * K) := by clear * - m2 m3 m4 m5 m6 m8 hlast j1 j5 j7 p1 p5 p6 p7 p8 g1 g5 g7 w8124 hs8125 l8228 hs8233 w8301 l8304 hs8315 w8319 w8320 A8318; rcases A8318 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A8318
      have l8322 := L1 (1) (s 6 + q) (by clear * - hs8321; omega) (by clear * - m6 m7 hs8125; omega)
      have l8323 := L0 (1) (s 6 + q - 1) (by clear * - m5 hs8315; omega) (by clear * - hs8321; omega)
      have A8324 := loc2u (s 1 - q)
      have w8325 := Wc (s 1 - q) (s 1) (by ring)
      have w8326 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs8327 : s 1 - q = (s 6 - 1 * K) := by clear * - hs8321; omega
      clear A8324
      have l8328 := L6 (-1) (s 1 - q) (by clear * - hs8321; omega) (by clear * - hs8233; omega)
      have l8329 := L5 (-1) (s 1 - q - 1) (by clear * - hs8315; omega) (by clear * - hs8327; omega)
      have A8330 := loc2u (s 4 - q)
      have w8331 := Wc (s 4 - q) (s 4) (by ring)
      have w8332 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs8333 : ((s 1 + 0 * K) < s 4 - q ∧ s 4 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 j1 j8 p1 p4 p0 g1 g8 hs8109 w8124 hs8125 l8228 hs8233 w8302 hs8303 l8305 w8332 A8330; rcases A8330 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A8330
      have l8334 := L1 (0) (s 4 - q) (by clear * - hs8333; omega) (by clear * - hs8333; omega)
      have l8335 := L1 (0) (s 4 - q - 1) (by clear * - hs8333; omega) (by clear * - hs8333; omega)
      have A8336 := loc2u (s 5 - q)
      have w8337 := Wc (s 5 - q) (s 5) (by ring)
      have w8338 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (clear * - hA m3 m5 m6 m7 m8 hlast j1 j4 j5 p1 p4 p5 g1 g4 g5 hs8109 w8301 hs8303 l8304 hs8315 hs8333 w8337 A8336; rcases A8336 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l8339 := L5 (-1) (s 0 - q) (by clear * - hs8303; omega) (by clear * - m5 hs8303; omega)
      have l8340 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs8303; omega) (by clear * - hs8303; omega)
      have A8341 := loc2t (s 5 + q)
      have w8342 := Wc (s 5) (s 5 + q) (by ring)
      have w8343 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs8344 : s 5 + q = (s 0 + 1 * K) := by clear * - hs8303; omega
      clear A8341
      have l8345 := L0 (1) (s 5 + q) (by clear * - hs8303; omega) (by clear * - m0 hs8303; omega)
      have l8346 := L8 (0) (s 5 + q - 1) (by clear * - m8 hlast hs8303; omega) (by clear * - hs8303; omega)
      have A8347 := loc2u (s 3 - q)
      have w8348 := Wc (s 3 - q) (s 3) (by ring)
      have w8349 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      exfalso; (clear * - m2 m3 m4 m5 m6 j1 j4 j8 p1 p4 p0 g1 g4 g8 w8107 hs8109 l8112 w8124 hs8125 l8228 hs8233 w8302 hs8303 l8340 w8348 A8347; rcases A8347 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

theorem sub8121 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8109 : s 0 + q = (s 2 + 0 * K))
    (hs8118 : s 2 - q = (s 0 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8107 := Wc (s 0) (s 0 + q) (by ring)
  have w8108 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8112 := L2 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - m2 hs8109; omega)
  have l8113 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8109; omega) (by clear * - hs8109; omega)
  have w8116 := Wc (s 2 - q) (s 2) (by ring)
  have w8117 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have l8119 := L0 (0) (s 2 - q) (by clear * - hs8109; omega) (by clear * - m0 hs8109; omega)
  have l8120 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8109; omega) (by clear * - hs8109; omega)
  have A8122 := loc2t (s 8 + q)
  have w8123 := Wc (s 8) (s 8 + q) (by ring)
  have w8124 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs8125 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 1 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j8 g8 hs8109 w8124 A8122; rcases A8122 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8122
  rcases hs8125 with hs8125 | hs8125 | hs8125
  ·
    have l8126 := L0 (1) (s 8 + q) (by clear * - hs8125; omega) (by clear * - hs8125; omega)
    have l8127 := L0 (1) (s 8 + q - 1) (by clear * - hs8125; omega) (by clear * - hs8125; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8123 l8126; omega
    have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w8108 l8113 w8123 l8126; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8123 l8126; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8123 l8126; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8123 l8126; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8123 l8126; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8123 l8126; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8123 l8126; omega
    have e8 : v 8 = 1 := by clear * - j8 g8 w8123 w8124 l8126 l8127; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
  ·
    have l8128 := L1 (1) (s 8 + q) (by clear * - hs8125; omega) (by clear * - m8 hlast hs8109; omega)
    have l8129 := L0 (1) (s 8 + q - 1) (by clear * - m0 hs8125; omega) (by clear * - hs8125; omega)
    exact sub8130 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8109 hs8118 hs8125
  ·
    have l8227 := L1 (1) (s 8 + q) (by clear * - hs8125; omega) (by clear * - hs8125; omega)
    have l8228 := L1 (1) (s 8 + q - 1) (by clear * - hs8125; omega) (by clear * - hs8125; omega)
    exact sub8229 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8109 hs8118 hs8125

theorem sub8114 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    (hs8109 : s 0 + q = (s 2 + 0 * K))
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have w8107 := Wc (s 0) (s 0 + q) (by ring)
  have w8108 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l8112 := L2 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - m2 hs8109; omega)
  have l8113 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8109; omega) (by clear * - hs8109; omega)
  have A8115 := loc2u (s 2 - q)
  have w8116 := Wc (s 2 - q) (s 2) (by ring)
  have w8117 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
  have hs8118 : s 2 - q = (s 0 + 0 * K) := by clear * - hs8109; omega
  clear A8115
  have l8119 := L0 (0) (s 2 - q) (by clear * - hs8109; omega) (by clear * - m0 hs8109; omega)
  have l8120 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8109; omega) (by clear * - hs8109; omega)
  exact sub8121 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8109 hs8118

theorem sub8105 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A8106 := loc2t (s 0 + q)
  have w8107 := Wc (s 0) (s 0 + q) (by ring)
  have w8108 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs8109 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j6 j7 j8 k2 k7 p1 p2 p3 p6 p7 p8 p0 g1 g3 g6 g8 w8107 w8108 A8106; rcases A8106 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8106
  rcases hs8109 with hs8109 | hs8109 | hs8109 | hs8109 | hs8109 | hs8109 | hs8109 | hs8109 | hs8109
  ·
    have l8110 := L0 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - hs8109; omega)
    have l8111 := L0 (0) (s 0 + q - 1) (by clear * - hs8109; omega) (by clear * - hs8109; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8108 l8111; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8108 l8111; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8108 l8111; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8108 l8111; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8108 l8111; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8108 l8111; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8108 l8111; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8108 l8111; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8108 l8111; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
  ·
    have l8112 := L2 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - m2 hs8109; omega)
    have l8113 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8109; omega) (by clear * - hs8109; omega)
    exact sub8114 K q s v H ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 hs8109
  ·
    have l8350 := L2 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - hs8109; omega)
    have l8351 := L2 (0) (s 0 + q - 1) (by clear * - hs8109; omega) (by clear * - hs8109; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8107 w8108 l8350 l8351; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w8107 w8108 l8350 l8351; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8107 w8108 l8350 l8351; omega
    have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w8107 w8108 l8350 l8351; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8107 w8108 l8350 l8351; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8107 w8108 l8350 l8351; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w8107 w8108 l8350 l8351; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8107 w8108 l8350 l8351; omega
    have e8 : v 8 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k7 p3 p4 p5 p6 p7 p8 p0 g3 g6 g8 w8107 w8108 l8350 l8351; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
  ·
    have l8352 := L4 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - m4 hs8109; omega)
    have l8353 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8109; omega) (by clear * - hs8109; omega)
    have A8354 := loc2u (s 0 - q)
    have w8355 := Wc (s 0 - q) (s 0) (by ring)
    have w8356 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs8357 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j8 p5 p8 p0 g0 g5 g8 w8107 hs8109 l8352 w8356 A8354; rcases A8354 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8354
    rcases hs8357 with hs8357 | hs8357 | hs8357 | hs8357 | hs8357
    ·
      have l8358 := L4 (-1) (s 0 - q) (by clear * - hs8357; omega) (by clear * - hs8357; omega)
      have l8359 := L4 (-1) (s 0 - q - 1) (by clear * - hs8357; omega) (by clear * - hs8357; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w8107 l8352 w8356 l8359; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8107 w8108 l8352 l8353 w8356 l8359; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8107 l8352 w8356 l8359; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8107 w8108 l8352 l8353 w8356 l8359; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8107 l8352 w8356 l8359; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8107 l8352 w8356 l8359; omega
      have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w8107 l8352 w8356 l8359; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8107 l8352 w8356 l8359; omega
      have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w8107 l8352 w8356 l8359; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
    ·
      have l8360 := L5 (-1) (s 0 - q) (by clear * - hs8357; omega) (by clear * - m5 hs8357; omega)
      have l8361 := L4 (-1) (s 0 - q - 1) (by clear * - hq1 hs8109; omega) (by clear * - hs8357; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w8107 l8352 w8356 l8361; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8107 w8108 l8352 l8353 w8356 l8361; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8107 l8352 w8356 l8361; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8107 w8108 l8352 l8353 w8356 l8361; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8107 l8352 w8356 l8361; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8107 l8352 w8356 l8361; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w8107 l8352 w8355 w8356 l8360 l8361; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8107 l8352 w8356 l8361; omega
      have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w8107 l8352 w8355 w8356 l8360 l8361; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
    ·
      have l8362 := L6 (-1) (s 0 - q) (by clear * - hs8357; omega) (by clear * - hs8357; omega)
      have l8363 := L6 (-1) (s 0 - q - 1) (by clear * - hs8357; omega) (by clear * - hs8357; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w8355 w8356 l8362 l8363; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8108 l8353 w8355 w8356 l8362 l8363; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8355 w8356 l8362 l8363; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8108 l8353 w8355 w8356 l8362 l8363; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8355 w8356 l8362 l8363; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8355 w8356 l8362 l8363; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w8355 w8356 l8362 l8363; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8355 w8356 l8362 l8363; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w8355 w8356 l8362 l8363; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
    ·
      have l8364 := L7 (-1) (s 0 - q) (by clear * - hs8357; omega) (by clear * - m7 hs8357; omega)
      have l8365 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs8357; omega) (by clear * - hs8357; omega)
      have A8366 := loc2t (s 4 + q)
      have w8367 := Wc (s 4) (s 4 + q) (by ring)
      have w8368 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      have hs8369 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) ∨ ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j4 j8 p8 g4 g8 hs8109 hs8357 w8367 w8368 A8366; rcases A8366 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A8366
      rcases hs8369 with hs8369 | hs8369
      ·
        have l8370 := L7 (0) (s 4 + q) (by clear * - hs8369; omega) (by clear * - hs8369; omega)
        have l8371 := L7 (0) (s 4 + q - 1) (by clear * - hs8369; omega) (by clear * - hs8369; omega)
        have A8372 := loc2t (s 5 + q)
        have w8373 := Wc (s 5) (s 5 + q) (by ring)
        have w8374 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
        exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 j4 j5 j8 p5 p8 g4 g5 g8 hs8357 w8368 hs8369 l8371 w8373 A8372; rcases A8372 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
      ·
        have l8375 := L8 (0) (s 4 + q) (by clear * - hs8369; omega) (by clear * - hs8369; omega)
        have l8376 := L8 (0) (s 4 + q - 1) (by clear * - hs8369; omega) (by clear * - hs8369; omega)
        have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8107 l8352 w8367 l8375; omega
        have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8107 w8108 l8352 l8353 w8367 l8375; omega
        have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8107 l8352 w8367 l8375; omega
        have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8107 w8108 l8352 l8353 w8367 l8375; omega
        have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8107 l8352 w8367 l8375; omega
        have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8107 l8352 w8367 l8375; omega
        have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w8107 l8352 w8367 l8375; omega
        have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8107 l8352 w8367 l8375; omega
        have e8 : v 8 = 1 := by clear * - j8 p8 g8 w8107 l8352 w8355 l8364 w8367 l8375; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
    ·
      have l8377 := L8 (-1) (s 0 - q) (by clear * - hs8357; omega) (by clear * - hs8357; omega)
      have l8378 := L8 (-1) (s 0 - q - 1) (by clear * - hs8357; omega) (by clear * - hs8357; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8355 l8377; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8108 l8353 w8355 l8377; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8355 l8377; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8108 l8353 w8355 l8377; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8355 l8377; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8355 l8377; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8355 l8377; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8355 l8377; omega
      have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8355 l8377; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
  ·
    have l8379 := L4 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - hs8109; omega)
    have l8380 := L4 (0) (s 0 + q - 1) (by clear * - hs8109; omega) (by clear * - hs8109; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8107 w8108 l8379 l8380; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w8107 w8108 l8379 l8380; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8107 w8108 l8379 l8380; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w8107 w8108 l8379 l8380; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8107 w8108 l8379 l8380; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8107 w8108 l8379 l8380; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w8107 w8108 l8379 l8380; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8107 w8108 l8379 l8380; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k7 p5 p6 p7 p8 p0 g6 g8 w8107 w8108 l8379 l8380; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
  ·
    have l8381 := L5 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - m5 hs8109; omega)
    have l8382 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs8109; omega) (by clear * - hs8109; omega)
    have A8383 := loc2u (s 0 - q)
    have w8384 := Wc (s 0 - q) (s 0) (by ring)
    have w8385 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs8386 : ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 7 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w8107 hs8109 l8381 w8385 A8383; rcases A8383 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8383
    rcases hs8386 with hs8386 | hs8386 | hs8386
    ·
      have l8387 := L6 (-1) (s 0 - q) (by clear * - hs8386; omega) (by clear * - hs8386; omega)
      have l8388 := L6 (-1) (s 0 - q - 1) (by clear * - hs8386; omega) (by clear * - hs8386; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w8384 w8385 l8387 l8388; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w8384 w8385 l8387 l8388; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8384 w8385 l8387 l8388; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w8384 w8385 l8387 l8388; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8384 w8385 l8387 l8388; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8384 w8385 l8387 l8388; omega
      have e6 : v 6 = 1 := by clear * - j6 p6 g6 w8107 l8381 w8384 l8387; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8384 w8385 l8387 l8388; omega
      have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w8384 w8385 l8387 l8388; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
    ·
      have l8389 := L7 (-1) (s 0 - q) (by clear * - hs8386; omega) (by clear * - m7 hs8386; omega)
      have l8390 := L6 (-1) (s 0 - q - 1) (by clear * - m6 hs8386; omega) (by clear * - hs8386; omega)
      have A8391 := loc2t (s 5 + q)
      have w8392 := Wc (s 5) (s 5 + q) (by ring)
      have w8393 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
      have hs8394 : ((s 7 + 0 * K) < s 5 + q ∧ s 5 + q < (s 8 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 m7 j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w8107 hs8109 l8381 hs8386 w8392 A8391; rcases A8391 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A8391
      have l8395 := L7 (0) (s 5 + q) (by clear * - hs8394; omega) (by clear * - hs8394; omega)
      have l8396 := L7 (0) (s 5 + q - 1) (by clear * - hs8394; omega) (by clear * - hs8394; omega)
      have A8397 := loc2t (s 7 + q)
      have w8398 := Wc (s 7) (s 7 + q) (by ring)
      have w8399 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs8400 : s 7 + q = (s 0 + 1 * K) := by clear * - hs8386; omega
      clear A8397
      have l8401 := L0 (1) (s 7 + q) (by clear * - hs8400; omega) (by clear * - m0 hs8400; omega)
      have l8402 := L8 (0) (s 7 + q - 1) (by clear * - m8 hlast hs8386; omega) (by clear * - hs8386; omega)
      have A8403 := loc2u (s 4 - q)
      have w8404 := Wc (s 4 - q) (s 4) (by ring)
      have w8405 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs8406 : ((s 8 - 1 * K) < s 4 - q ∧ s 4 - q < (s 0 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 j4 j5 p5 g4 g5 hs8109 hs8386 w8392 l8395 w8405 A8403; rcases A8403 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A8403
      have l8407 := L8 (-1) (s 4 - q) (by clear * - hs8406; omega) (by clear * - hs8406; omega)
      have l8408 := L8 (-1) (s 4 - q - 1) (by clear * - hs8406; omega) (by clear * - hs8406; omega)
      have A8409 := loc2t (s 4 + q)
      have w8410 := Wc (s 4) (s 4 + q) (by ring)
      have w8411 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
      exfalso; (clear * - hA m0 m1 m2 m3 m5 j4 j5 j8 p5 p8 p0 g4 g5 g8 w8108 hs8109 l8382 hs8386 hs8394 hs8406 w8411 A8409; rcases A8409 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
    ·
      have l8412 := L8 (-1) (s 0 - q) (by clear * - hs8386; omega) (by clear * - hs8386; omega)
      have l8413 := L8 (-1) (s 0 - q - 1) (by clear * - hs8386; omega) (by clear * - hs8386; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8384 l8412; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8384 l8412; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8384 l8412; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8384 l8412; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8384 l8412; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8384 l8412; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w8107 l8381 w8384 l8412; omega
      have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8384 l8412; omega
      have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k7 p6 p7 p8 p0 g6 g8 w8107 l8381 w8384 l8412; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
  ·
    have l8414 := L6 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - hs8109; omega)
    have l8415 := L6 (0) (s 0 + q - 1) (by clear * - hs8109; omega) (by clear * - hs8109; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8107 w8108 l8414 l8415; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w8107 w8108 l8414 l8415; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8107 w8108 l8414 l8415; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w8107 w8108 l8414 l8415; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8107 w8108 l8414 l8415; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8107 w8108 l8414 l8415; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w8107 w8108 l8414 l8415; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 g7 w8107 w8108 l8414 l8415; omega
    have e8 : v 8 = 1 := by clear * - j0 j7 j8 k7 p7 p8 p0 g8 w8107 w8108 l8414 l8415; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
  ·
    have l8416 := L7 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - m7 hs8109; omega)
    have l8417 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs8109; omega) (by clear * - hs8109; omega)
    have A8418 := loc2t (s 7 + q)
    have w8419 := Wc (s 7) (s 7 + q) (by ring)
    have w8420 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs8421 : ((s 7 + 0 * K) < s 7 + q ∧ s 7 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j8 p8 g8 hs8109 w8419 A8418; rcases A8418 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8418
    have l8422 := L7 (0) (s 7 + q) (by clear * - hs8421; omega) (by clear * - hs8421; omega)
    have l8423 := L7 (0) (s 7 + q - 1) (by clear * - hs8421; omega) (by clear * - hs8421; omega)
    have A8424 := loc2t (s 1 + q)
    have w8425 := Wc (s 1) (s 1 + q) (by ring)
    have w8426 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs8427 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 hs8109 hs8421; omega
    clear A8424
    have l8428 := L7 (0) (s 1 + q) (by clear * - hs8427; omega) (by clear * - hs8427; omega)
    have l8429 := L7 (0) (s 1 + q - 1) (by clear * - hs8427; omega) (by clear * - hs8427; omega)
    have A8430 := loc2t (s 2 + q)
    have w8431 := Wc (s 2) (s 2 + q) (by ring)
    have w8432 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8433 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 hs8421 hs8427; omega
    clear A8430
    have l8434 := L7 (0) (s 2 + q) (by clear * - hs8433; omega) (by clear * - hs8433; omega)
    have l8435 := L7 (0) (s 2 + q - 1) (by clear * - hs8433; omega) (by clear * - hs8433; omega)
    have A8436 := loc2t (s 3 + q)
    have w8437 := Wc (s 3) (s 3 + q) (by ring)
    have w8438 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8439 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 hs8421 hs8427; omega
    clear A8436
    have l8440 := L7 (0) (s 3 + q) (by clear * - hs8439; omega) (by clear * - hs8439; omega)
    have l8441 := L7 (0) (s 3 + q - 1) (by clear * - hs8439; omega) (by clear * - hs8439; omega)
    have A8442 := loc2t (s 4 + q)
    have w8443 := Wc (s 4) (s 4 + q) (by ring)
    have w8444 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs8445 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 hs8421 hs8427; omega
    clear A8442
    have l8446 := L7 (0) (s 4 + q) (by clear * - hs8445; omega) (by clear * - hs8445; omega)
    have l8447 := L7 (0) (s 4 + q - 1) (by clear * - hs8445; omega) (by clear * - hs8445; omega)
    have A8448 := loc2t (s 5 + q)
    have w8449 := Wc (s 5) (s 5 + q) (by ring)
    have w8450 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j4 j5 p4 p5 g4 g5 hs8421 hs8427 w8437 l8440 w8449 A8448; rcases A8448 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8451 := L8 (0) (s 0 + q) (by clear * - hs8109; omega) (by clear * - hs8109; omega)
    have l8452 := L8 (0) (s 0 + q - 1) (by clear * - hs8109; omega) (by clear * - hs8109; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8107 l8451; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8107 l8451; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8107 l8451; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8107 l8451; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8107 l8451; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8107 l8451; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8107 l8451; omega
    have e7 : v 7 = -1 := by clear * - j0 k7 p0 g7 w8107 l8451; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k7 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g8 w8107 l8451; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T30
theorem sub8453 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A8454 := loc2t (s 0 + q)
  have w8455 := Wc (s 0) (s 0 + q) (by ring)
  have w8456 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs8457 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 2 + 0 * K) ∨ ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8455 w8456 A8454; rcases A8454 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8454
  rcases hs8457 with hs8457 | hs8457 | hs8457 | hs8457 | hs8457 | hs8457 | hs8457 | hs8457 | hs8457
  ·
    have l8458 := L0 (0) (s 0 + q) (by clear * - hs8457; omega) (by clear * - hs8457; omega)
    have l8459 := L0 (0) (s 0 + q - 1) (by clear * - hs8457; omega) (by clear * - hs8457; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8456 l8459; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8456 l8459; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8456 l8459; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8456 l8459; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8456 l8459; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8456 l8459; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8456 l8459; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8456 l8459; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w8456 l8459; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
  ·
    have l8460 := L2 (0) (s 0 + q) (by clear * - hs8457; omega) (by clear * - m2 hs8457; omega)
    have l8461 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8457; omega) (by clear * - hs8457; omega)
    have A8462 := loc2u (s 2 - q)
    have w8463 := Wc (s 2 - q) (s 2) (by ring)
    have w8464 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs8465 : s 2 - q = (s 0 + 0 * K) := by clear * - hs8457; omega
    clear A8462
    have l8466 := L0 (0) (s 2 - q) (by clear * - hs8457; omega) (by clear * - m0 hs8457; omega)
    have l8467 := L8 (-1) (s 2 - q - 1) (by clear * - m8 hlast hs8457; omega) (by clear * - hs8457; omega)
    have A8468 := loc2t (s 8 + q)
    have w8469 := Wc (s 8) (s 8 + q) (by ring)
    have w8470 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs8471 : ((s 8 + 0 * K) < s 8 + q ∧ s 8 + q < (s 0 + 1 * K)) ∨ s 8 + q = (s 0 + 1 * K) ∨ ((s 1 + 1 * K) < s 8 + q ∧ s 8 + q < (s 2 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j8 p0 g0 g8 hs8457 w8470 A8468; rcases A8468 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8468
    rcases hs8471 with hs8471 | hs8471 | hs8471
    ·
      have l8472 := L8 (0) (s 8 + q) (by clear * - hs8471; omega) (by clear * - hs8471; omega)
      have l8473 := L8 (0) (s 8 + q - 1) (by clear * - hs8471; omega) (by clear * - hs8471; omega)
      have A8474 := loc2t (s 2 + q)
      have w8475 := Wc (s 2) (s 2 + q) (by ring)
      have w8476 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
      have hs8477 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 hs8457 hs8471; omega
      clear A8474
      have l8478 := L8 (0) (s 2 + q) (by clear * - hs8477; omega) (by clear * - hs8477; omega)
      have l8479 := L8 (0) (s 2 + q - 1) (by clear * - hs8477; omega) (by clear * - hs8477; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8455 l8460 w8475 l8478; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w8455 w8456 l8460 l8461 w8475 l8478; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8455 l8460 w8475 l8478; omega
      have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w8455 l8460 w8470 l8473 w8475 l8478; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8455 l8460 w8475 l8478; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8455 l8460 w8475 l8478; omega
      have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w8455 l8460 w8470 l8473 w8475 l8478; omega
      have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w8455 l8460 w8470 l8473 w8475 l8478; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w8455 l8460 w8475 l8478; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
    ·
      have l8480 := L0 (1) (s 8 + q) (by clear * - hs8471; omega) (by clear * - m0 hs8471; omega)
      have l8481 := L8 (0) (s 8 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs8471; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8469 l8480; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w8456 l8461 w8469 l8480; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8469 l8480; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8469 w8470 l8480 l8481; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8469 l8480; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8469 l8480; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8469 w8470 l8480 l8481; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8469 w8470 l8480 l8481; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w8469 l8480; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
    ·
      have l8482 := L1 (1) (s 8 + q) (by clear * - hs8471; omega) (by clear * - hs8471; omega)
      have l8483 := L1 (1) (s 8 + q - 1) (by clear * - hs8471; omega) (by clear * - hs8471; omega)
      have A8484 := loc2u (s 3 - q)
      have w8485 := Wc (s 3 - q) (s 3) (by ring)
      have w8486 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
      have hs8487 : s 3 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 3 - q ∧ s 3 - q < (s 2 + 0 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 j0 j2 j3 j8 k2 p2 p3 p0 g3 g8 hs8457 w8470 hs8471 l8483 w8485 A8484; rcases A8484 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      clear A8484
      rcases hs8487 with hs8487 | hs8487
      ·
        have l8488 := L1 (0) (s 3 - q) (by clear * - hs8487; omega) (by clear * - hs8471 hs8487; omega)
        have l8489 := L0 (0) (s 3 - q - 1) (by clear * - m2 hs8457; omega) (by clear * - hs8487; omega)
        have A8490 := loc2t (s 1 + q)
        have w8491 := Wc (s 1) (s 1 + q) (by ring)
        have w8492 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
        have hs8493 : s 1 + q = (s 3 + 0 * K) := by clear * - hs8487; omega
        clear A8490
        have l8494 := L3 (0) (s 1 + q) (by clear * - hs8487; omega) (by clear * - m3 hs8487; omega)
        have l8495 := L2 (0) (s 1 + q - 1) (by clear * - m0 hs8457; omega) (by clear * - hs8487; omega)
        have A8496 := loc2t (s 2 + q)
        have w8497 := Wc (s 2) (s 2 + q) (by ring)
        have w8498 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
        have hs8499 : s 2 + q = (s 4 + 0 * K) ∨ ((s 4 + 0 * K) < s 2 + q ∧ s 2 + q < (s 5 + 0 * K)) ∨ s 2 + q = (s 5 + 0 * K) ∨ ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) ∨ s 2 + q = (s 8 + 0 * K) ∨ ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j3 j4 j5 j6 j7 j8 k4 k5 p2 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 g8 w8455 hs8457 l8460 w8470 l8483 hs8487 w8497 w8498 A8496; rcases A8496 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
        clear A8496
        rcases hs8499 with hs8499 | hs8499 | hs8499 | hs8499 | hs8499 | hs8499
        ·
          have l8500 := L4 (0) (s 2 + q) (by clear * - hs8499; omega) (by clear * - m4 hs8499; omega)
          have l8501 := L3 (0) (s 2 + q - 1) (by clear * - hs8471 hs8487; omega) (by clear * - hs8499; omega)
          have A8502 := loc2t (s 4 + q)
          have w8503 := Wc (s 4) (s 4 + q) (by ring)
          have w8504 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
          have hs8505 : ((s 1 + 1 * K) < s 4 + q ∧ s 4 + q < (s 2 + 1 * K)) := by clear * - hA m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j2 j3 j8 k2 p2 p3 p4 p0 g3 g8 hs8457 w8470 l8483 hs8499 w8504 A8502; rcases A8502 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A8502
          have l8506 := L1 (1) (s 4 + q) (by clear * - hs8505; omega) (by clear * - hs8505; omega)
          have l8507 := L1 (1) (s 4 + q - 1) (by clear * - hs8505; omega) (by clear * - hs8505; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p0 g0 g8 w8455 l8460 w8470 l8483 w8497 l8500 w8503 l8506; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 g1 w8455 l8460 w8497 l8500 w8503 l8506; omega
          have e2 : v 2 = -1 := by clear * - j2 p2 g2 w8497 l8500 w8503 l8506; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 g3 w8485 l8488 w8497 l8500 w8503 l8506; omega
          have e4 : v 4 = -1 := by clear * - j4 p4 g4 w8485 l8488 w8503 l8506; omega
          have e5 : v 5 = -1 := by clear * - j0 j8 k5 p0 g5 g8 w8455 l8460 w8470 l8483 w8497 l8500 w8503 l8506; omega
          have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 p5 p6 p7 p8 p0 g6 g7 g8 w8455 l8460 w8470 l8483 w8497 l8500 w8503 l8506; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 p5 p6 p7 p8 p0 g6 g7 g8 w8455 l8460 w8470 l8483 w8497 l8500 w8503 l8506; omega
          have e8 : v 8 = -1 := by clear * - j8 p0 g8 w8456 l8461 w8470 l8483; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
        ·
          have l8508 := L4 (0) (s 2 + q) (by clear * - hs8499; omega) (by clear * - hs8499; omega)
          have l8509 := L4 (0) (s 2 + q - 1) (by clear * - hs8499; omega) (by clear * - hs8499; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p2 p0 g0 g8 w8455 l8460 w8470 l8483 w8497 w8498 l8508 l8509; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w8455 l8460 w8497 w8498 l8508 l8509; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w8497 w8498 l8508 l8509; omega
          have e3 : v 3 = 1 := by clear * - j3 p2 p3 g3 w8485 l8488 w8497 w8498 l8508 l8509; omega
          have e4 : v 4 = -1 := by clear * - j4 p2 p4 g4 w8485 l8488 w8498 l8509; omega
          have e5 : v 5 = -1 := by clear * - j0 j8 k5 p2 p0 g5 g8 w8455 l8460 w8470 l8483 w8497 w8498 l8508 l8509; omega
          have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 p2 p5 p6 p7 p8 p0 g6 g7 g8 w8455 l8460 w8470 l8483 w8497 w8498 l8508 l8509; omega
          have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 p2 p5 p6 p7 p8 p0 g6 g7 g8 w8455 l8460 w8470 l8483 w8497 w8498 l8508 l8509; omega
          have e8 : v 8 = -1 := by clear * - j8 p0 g8 w8456 l8461 w8470 l8483; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
        ·
          have l8510 := L5 (0) (s 2 + q) (by clear * - hs8499; omega) (by clear * - m5 hs8499; omega)
          have l8511 := L4 (0) (s 2 + q - 1) (by clear * - m4 hs8499; omega) (by clear * - hs8499; omega)
          have A8512 := loc2t (s 5 + q)
          have w8513 := Wc (s 5) (s 5 + q) (by ring)
          have w8514 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
          have hs8515 : ((s 0 + 1 * K) < s 5 + q ∧ s 5 + q < (s 1 + 1 * K)) := by clear * - hA m2 m3 m4 m5 m6 m7 m8 hlast j4 j5 p4 p5 g4 g5 hs8457 w8485 l8488 hs8499 w8513 A8512; rcases A8512 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
          clear A8512
          have l8516 := L0 (1) (s 5 + q) (by clear * - hs8515; omega) (by clear * - hs8515; omega)
          have l8517 := L0 (1) (s 5 + q - 1) (by clear * - hs8515; omega) (by clear * - hs8515; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p2 p5 p0 g0 g8 w8470 l8483 w8498 l8511 w8514 l8517; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 p5 g1 w8498 l8511 w8514 l8517; omega
          have e2 : v 2 = -1 := by clear * - j0 j8 k2 p2 p5 p0 g2 g8 w8470 l8483 w8498 l8511 w8514 l8517; omega
          have e3 : v 3 = 1 := by clear * - j0 j2 j3 j8 k2 p2 p3 p5 p0 g3 g8 w8470 l8483 w8485 l8488 w8498 l8511 w8514 l8517; omega
          have e4 : v 4 = -1 := by clear * - j4 p2 p4 g4 w8485 l8488 w8498 l8511; omega
          have e5 : v 5 = -1 := by clear * - j5 g5 w8513 w8514 l8516 l8517; omega
          have e6 : v 6 = 1 := by clear * - j6 j7 p2 p5 p6 p7 p8 g6 g7 w8470 l8483 w8498 l8511 w8513 w8514 l8516 l8517; omega
          have e7 : v 7 = 1 := by clear * - j6 j7 p2 p5 p6 p7 p8 g6 g7 w8470 l8483 w8498 l8511 w8513 w8514 l8516 l8517; omega
          have e8 : v 8 = -1 := by clear * - j8 p0 g8 w8456 l8461 w8470 l8483; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
        ·
          have l8518 := L6 (0) (s 2 + q) (by clear * - hs8499; omega) (by clear * - hs8499; omega)
          have l8519 := L6 (0) (s 2 + q - 1) (by clear * - hs8499; omega) (by clear * - hs8499; omega)
          have e0 : v 0 = -1 := by clear * - j0 j8 p2 p0 g0 g8 w8455 l8460 w8470 l8483 w8497 w8498 l8518 l8519; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w8455 l8460 w8497 w8498 l8518 l8519; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w8497 w8498 l8518 l8519; omega
          have e3 : v 3 = 1 := by clear * - j3 p2 p3 g3 w8485 l8488 w8497 w8498 l8518 l8519; omega
          have e4 : v 4 = -1 := by clear * - j0 j8 k4 p2 p0 g4 g8 w8455 l8460 w8470 l8483 w8497 w8498 l8518 l8519; omega
          have e5 : v 5 = -1 := by clear * - j0 j8 k5 p2 p0 g5 g8 w8455 l8460 w8470 l8483 w8497 w8498 l8518 l8519; omega
          have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j8 k4 k5 p2 p3 p4 p5 p6 p0 g3 g6 g8 w8455 l8460 w8470 l8483 w8497 w8498 l8518 l8519; omega
          have e7 : v 7 = 1 := by clear * - j7 p2 p7 p8 g7 w8470 l8483 w8498 l8519; omega
          have e8 : v 8 = -1 := by clear * - j8 p0 g8 w8456 l8461 w8470 l8483; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
        ·
          have l8520 := L8 (0) (s 2 + q) (by clear * - hs8499; omega) (by clear * - hq1 hs8457; omega)
          have l8521 := L7 (0) (s 2 + q - 1) (by clear * - m7 hs8499; omega) (by clear * - hs8499; omega)
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8455 l8460 w8497 l8520; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w8455 w8456 l8460 l8461 w8497 l8520; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8455 l8460 w8497 l8520; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p0 g3 w8456 l8461 w8485 l8488 w8497 l8520; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8455 l8460 w8497 l8520; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8455 l8460 w8497 l8520; omega
          have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w8455 w8456 l8460 l8461 w8470 l8483 w8497 l8520; omega
          have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w8455 w8456 l8460 l8461 w8470 l8483 w8497 l8520; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w8455 l8460 w8497 l8520; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
        ·
          have l8522 := L8 (0) (s 2 + q) (by clear * - hs8499; omega) (by clear * - hs8499; omega)
          have l8523 := L8 (0) (s 2 + q - 1) (by clear * - hs8499; omega) (by clear * - hs8499; omega)
          have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8455 l8460 w8497 l8522; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p0 g1 w8455 w8456 l8460 l8461 w8497 l8522; omega
          have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8455 l8460 w8497 l8522; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p0 g3 w8456 l8461 w8485 l8488 w8497 l8522; omega
          have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8455 l8460 w8497 l8522; omega
          have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8455 l8460 w8497 l8522; omega
          have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w8455 w8456 l8460 l8461 w8470 l8483 w8497 l8522; omega
          have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 k4 k5 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w8455 w8456 l8460 l8461 w8470 l8483 w8497 l8522; omega
          have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w8455 l8460 w8497 l8522; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
      ·
        have l8524 := L1 (0) (s 3 - q) (by clear * - hs8487; omega) (by clear * - hs8487; omega)
        have l8525 := L1 (0) (s 3 - q - 1) (by clear * - hs8487; omega) (by clear * - hs8487; omega)
        have e0 : v 0 = -1 := by clear * - j0 j8 p3 p0 g0 g8 w8455 l8460 w8470 l8483 w8486 l8525; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p3 g1 w8455 l8460 w8486 l8525; omega
        have e2 : v 2 = -1 := by clear * - j2 p2 p3 g2 w8486 l8525; omega
        have e3 : v 3 = 1 := by clear * - j3 g3 w8485 w8486 l8524 l8525; omega
        have e4 : v 4 = -1 := by clear * - j0 j8 k4 p3 p0 g4 g8 w8455 l8460 w8470 l8483 w8486 l8525; omega
        have e5 : v 5 = -1 := by clear * - j0 j8 k5 p3 p0 g5 g8 w8455 l8460 w8470 l8483 w8486 l8525; omega
        have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 g8 w8455 l8460 w8470 l8483 w8486 l8525; omega
        have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 g8 w8455 l8460 w8470 l8483 w8486 l8525; omega
        have e8 : v 8 = -1 := by clear * - j8 p0 g8 w8456 l8461 w8470 l8483; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
  ·
    have l8526 := L2 (0) (s 0 + q) (by clear * - hs8457; omega) (by clear * - hs8457; omega)
    have l8527 := L2 (0) (s 0 + q - 1) (by clear * - hs8457; omega) (by clear * - hs8457; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8455 w8456 l8526 l8527; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 k2 p1 p2 g1 w8455 w8456 l8526 l8527; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8455 w8456 l8526 l8527; omega
    have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k8 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w8455 w8456 l8526 l8527; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8455 w8456 l8526 l8527; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8455 w8456 l8526 l8527; omega
    have e6 : v 6 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k8 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w8455 w8456 l8526 l8527; omega
    have e7 : v 7 = 1 := by clear * - j0 j3 j4 j5 j6 j7 j8 k4 k5 k8 p3 p4 p5 p6 p7 p8 p0 g3 g6 g7 w8455 w8456 l8526 l8527; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w8455 w8456 l8526 l8527; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
  ·
    have l8528 := L4 (0) (s 0 + q) (by clear * - hs8457; omega) (by clear * - m4 hs8457; omega)
    have l8529 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8457; omega) (by clear * - hs8457; omega)
    have A8530 := loc2u (s 0 - q)
    have w8531 := Wc (s 0 - q) (s 0) (by ring)
    have w8532 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs8533 : ((s 4 - 1 * K) < s 0 - q ∧ s 0 - q < (s 5 - 1 * K)) ∨ s 0 - q = (s 5 - 1 * K) ∨ ((s 6 - 1 * K) < s 0 - q ∧ s 0 - q < (s 7 - 1 * K)) ∨ s 0 - q = (s 8 - 1 * K) ∨ ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j5 j8 p5 p8 p0 g0 g5 g8 w8455 hs8457 l8528 w8531 w8532 A8530; rcases A8530 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8530
    rcases hs8533 with hs8533 | hs8533 | hs8533 | hs8533 | hs8533
    ·
      have l8534 := L4 (-1) (s 0 - q) (by clear * - hs8533; omega) (by clear * - hs8533; omega)
      have l8535 := L4 (-1) (s 0 - q - 1) (by clear * - hs8533; omega) (by clear * - hs8533; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w8455 l8528 w8532 l8535; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8455 w8456 l8528 l8529 w8532 l8535; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8455 l8528 w8532 l8535; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8455 w8456 l8528 l8529 w8532 l8535; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8455 l8528 w8532 l8535; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8455 l8528 w8532 l8535; omega
      have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w8455 l8528 w8532 l8535; omega
      have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w8455 l8528 w8532 l8535; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w8455 l8528 w8532 l8535; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
    ·
      have l8536 := L5 (-1) (s 0 - q) (by clear * - hs8533; omega) (by clear * - m5 hs8533; omega)
      have l8537 := L4 (-1) (s 0 - q - 1) (by clear * - m4 hs8533; omega) (by clear * - hs8533; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w8455 l8528 w8532 l8537; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8455 w8456 l8528 l8529 w8532 l8537; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8455 l8528 w8532 l8537; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8455 w8456 l8528 l8529 w8532 l8537; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8455 l8528 w8532 l8537; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8455 l8528 w8532 l8537; omega
      have e6 : v 6 = 1 := by clear * - j0 j6 j7 j8 k8 p6 p7 p8 p0 g6 g7 w8455 l8528 w8531 w8532 l8536 l8537; omega
      have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 k8 p6 p7 p8 p0 g6 g7 w8455 l8528 w8531 w8532 l8536 l8537; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w8455 l8528 w8532 l8537; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
    ·
      have l8538 := L6 (-1) (s 0 - q) (by clear * - hs8533; omega) (by clear * - hs8533; omega)
      have l8539 := L6 (-1) (s 0 - q - 1) (by clear * - hs8533; omega) (by clear * - hs8533; omega)
      have e0 : v 0 = -1 := by clear * - j0 g0 w8531 w8532 l8538 l8539; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8456 l8529 w8531 w8532 l8538 l8539; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8531 w8532 l8538 l8539; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8456 l8529 w8531 w8532 l8538 l8539; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8531 w8532 l8538 l8539; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8531 w8532 l8538 l8539; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w8531 w8532 l8538 l8539; omega
      have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w8531 w8532 l8538 l8539; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 g8 w8531 w8532 l8538 l8539; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
    ·
      have l8540 := L8 (-1) (s 0 - q) (by clear * - hs8533; omega) (by clear * - hq1 hq2; omega)
      have l8541 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs8533; omega) (by clear * - hs8533; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8531 l8540; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8456 l8529 w8531 l8540; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8531 l8540; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8456 l8529 w8531 l8540; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8531 l8540; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8531 l8540; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 g7 w8531 w8532 l8540 l8541; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 g7 w8531 w8532 l8540 l8541; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w8531 l8540; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
    ·
      have l8542 := L8 (-1) (s 0 - q) (by clear * - hs8533; omega) (by clear * - hs8533; omega)
      have l8543 := L8 (-1) (s 0 - q - 1) (by clear * - hs8533; omega) (by clear * - hs8533; omega)
      have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8531 l8542; omega
      have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8456 l8529 w8531 l8542; omega
      have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8531 l8542; omega
      have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 k2 p1 p2 p3 p0 g1 g3 w8456 l8529 w8531 l8542; omega
      have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8531 l8542; omega
      have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8531 l8542; omega
      have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8531 l8542; omega
      have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8531 l8542; omega
      have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w8531 l8542; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
  ·
    have l8544 := L4 (0) (s 0 + q) (by clear * - hs8457; omega) (by clear * - hs8457; omega)
    have l8545 := L4 (0) (s 0 + q - 1) (by clear * - hs8457; omega) (by clear * - hs8457; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8455 w8456 l8544 l8545; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w8455 w8456 l8544 l8545; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8455 w8456 l8544 l8545; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k2 k4 p1 p2 p3 p4 g1 g3 w8455 w8456 l8544 l8545; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8455 w8456 l8544 l8545; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8455 w8456 l8544 l8545; omega
    have e6 : v 6 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w8455 w8456 l8544 l8545; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k8 p5 p6 p7 p8 p0 g6 g7 w8455 w8456 l8544 l8545; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w8455 w8456 l8544 l8545; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
  ·
    have l8546 := L5 (0) (s 0 + q) (by clear * - hs8457; omega) (by clear * - m5 hs8457; omega)
    have l8547 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs8457; omega) (by clear * - hs8457; omega)
    have A8548 := loc2t (s 5 + q)
    have w8549 := Wc (s 5) (s 5 + q) (by ring)
    have w8550 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs8551 : ((s 5 + 0 * K) < s 5 + q ∧ s 5 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j6 j7 j8 k8 p6 p7 p8 p0 g6 g7 w8455 hs8457 l8546 w8549 A8548; rcases A8548 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8548
    have l8552 := L5 (0) (s 5 + q) (by clear * - hs8551; omega) (by clear * - hs8551; omega)
    have l8553 := L5 (0) (s 5 + q - 1) (by clear * - hs8551; omega) (by clear * - hs8551; omega)
    have A8554 := loc2t (s 1 + q)
    have w8555 := Wc (s 1) (s 1 + q) (by ring)
    have w8556 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs8557 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs8457 hs8551; omega
    clear A8554
    have l8558 := L5 (0) (s 1 + q) (by clear * - hs8557; omega) (by clear * - hs8557; omega)
    have l8559 := L5 (0) (s 1 + q - 1) (by clear * - hs8557; omega) (by clear * - hs8557; omega)
    have A8560 := loc2t (s 2 + q)
    have w8561 := Wc (s 2) (s 2 + q) (by ring)
    have w8562 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8563 : ((s 5 + 0 * K) < s 2 + q ∧ s 2 + q < (s 6 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 hs8457 hs8551; omega
    clear A8560
    have l8564 := L5 (0) (s 2 + q) (by clear * - hs8563; omega) (by clear * - hs8563; omega)
    have l8565 := L5 (0) (s 2 + q - 1) (by clear * - hs8563; omega) (by clear * - hs8563; omega)
    have A8566 := loc2t (s 3 + q)
    have w8567 := Wc (s 3) (s 3 + q) (by ring)
    have w8568 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m6 m7 m8 hlast j4 j5 p4 p5 g4 g5 hs8457 hs8551 w8567 A8566; rcases A8566 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8569 := L6 (0) (s 0 + q) (by clear * - hs8457; omega) (by clear * - hs8457; omega)
    have l8570 := L6 (0) (s 0 + q - 1) (by clear * - hs8457; omega) (by clear * - hs8457; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w8455 w8456 l8569 l8570; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w8455 w8456 l8569 l8570; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w8455 w8456 l8569 l8570; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w8455 w8456 l8569 l8570; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 g4 w8455 w8456 l8569 l8570; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w8455 w8456 l8569 l8570; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 k2 k4 k5 p1 p2 p3 p4 p5 p6 g1 g3 g6 w8455 w8456 l8569 l8570; omega
    have e7 : v 7 = 1 := by clear * - j0 j7 j8 k8 p7 p8 p0 g7 w8455 w8456 l8569 l8570; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 g8 w8455 w8456 l8569 l8570; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
  ·
    have l8571 := L8 (0) (s 0 + q) (by clear * - hs8457; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast; omega)
    have l8572 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs8457; omega) (by clear * - hs8457; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8455 l8571; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 g7 w8455 w8456 l8571 l8572; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8455 l8571; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 g7 w8455 w8456 l8571 l8572; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8455 l8571; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8455 l8571; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 g7 w8455 w8456 l8571 l8572; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p0 g1 g3 g6 g7 w8455 w8456 l8571 l8572; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w8455 l8571; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
  ·
    have l8573 := L8 (0) (s 0 + q) (by clear * - hs8457; omega) (by clear * - hs8457; omega)
    have l8574 := L8 (0) (s 0 + q - 1) (by clear * - hs8457; omega) (by clear * - hs8457; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w8455 l8573; omega
    have e1 : v 1 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8455 l8573; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w8455 l8573; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8455 l8573; omega
    have e4 : v 4 = -1 := by clear * - j0 k4 p0 g4 w8455 l8573; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w8455 l8573; omega
    have e6 : v 6 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8455 l8573; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 k8 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 w8455 l8573; omega
    have e8 : v 8 = -1 := by clear * - j0 k8 p0 g8 w8455 l8573; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T31
theorem sub8575 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A8576 := loc2t (s 0 + q)
  have w8577 := Wc (s 0) (s 0 + q) (by ring)
  have w8578 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs8579 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k2 k4 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g6 g7 g8 w8577 w8578 A8576; rcases A8576 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8576
  rcases hs8579 with hs8579 | hs8579 | hs8579
  ·
    have l8580 := L2 (0) (s 0 + q) (by clear * - hs8579; omega) (by clear * - m2 hs8579; omega)
    have l8581 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8579; omega) (by clear * - hs8579; omega)
    have A8582 := loc2t (s 6 + q)
    have w8583 := Wc (s 6) (s 6 + q) (by ring)
    have w8584 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs8585 : ((s 0 + 1 * K) < s 6 + q ∧ s 6 + q < (s 1 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j6 j7 j8 p7 p8 p0 g6 g7 g8 w8578 hs8579 l8581 w8583 w8584 A8582; rcases A8582 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8582
    have l8586 := L0 (1) (s 6 + q) (by clear * - hs8585; omega) (by clear * - hs8585; omega)
    have l8587 := L0 (1) (s 6 + q - 1) (by clear * - hs8585; omega) (by clear * - hs8585; omega)
    have A8588 := loc2t (s 7 + q)
    have w8589 := Wc (s 7) (s 7 + q) (by ring)
    have w8590 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs8591 : s 7 + q = (s 1 + 1 * K) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j6 j7 j8 p7 p8 p0 g6 g7 g8 w8578 hs8579 l8581 w8584 hs8585 l8587 w8589 w8590 A8588; rcases A8588 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8588
    have l8592 := L1 (1) (s 7 + q) (by clear * - hs8591; omega) (by clear * - m1 hs8591; omega)
    have l8593 := L0 (1) (s 7 + q - 1) (by clear * - m6 hs8585; omega) (by clear * - hs8591; omega)
    have A8594 := loc2t (s 1 + q)
    have w8595 := Wc (s 1) (s 1 + q) (by ring)
    have w8596 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs8597 : s 1 + q = (s 3 + 0 * K) := by clear * - hq1 m1 m2 m7 m8 hlast j4 j5 j6 j7 j8 p1 p4 p5 p7 p8 p0 g4 g5 g6 g7 g8 w8578 l8581 w8584 hs8585 l8587 hs8591 w8595 w8596 A8594; rcases A8594 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8594
    have l8598 := L3 (0) (s 1 + q) (by clear * - hs8597; omega) (by clear * - m3 hs8597; omega)
    have l8599 := L2 (0) (s 1 + q - 1) (by clear * - hs8579 hs8585; omega) (by clear * - hs8597; omega)
    have A8600 := loc2t (s 3 + q)
    have w8601 := Wc (s 3) (s 3 + q) (by ring)
    have w8602 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hA m3 m4 m5 m7 m8 hlast j4 j5 j6 j7 j8 p3 p4 p5 p6 p7 p8 p0 g4 g5 g6 g7 g8 w8577 w8578 l8580 l8581 w8584 hs8585 l8587 hs8591 hs8597 w8601 w8602 A8600; rcases A8600 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8603 := L4 (0) (s 0 + q) (by clear * - hs8579; omega) (by clear * - m4 hs8579; omega)
    have l8604 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8579; omega) (by clear * - hs8579; omega)
    have A8605 := loc2u (s 0 - q)
    have w8606 := Wc (s 0 - q) (s 0) (by ring)
    have w8607 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 j0 j5 j6 j7 j8 k5 p5 p6 p7 p8 p0 g6 g7 g8 w8577 hs8579 l8603 w8606 w8607 A8605; rcases A8605 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8608 := L5 (0) (s 0 + q) (by clear * - hs8579; omega) (by clear * - m5 hs8579; omega)
    have l8609 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs8579; omega) (by clear * - hs8579; omega)
    have A8610 := loc2t (s 4 + q)
    have w8611 := Wc (s 4) (s 4 + q) (by ring)
    have w8612 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs8613 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j4 j6 j7 j8 p6 p7 p8 p0 g4 g6 g7 g8 w8578 hs8579 l8609 w8612 A8610; rcases A8610 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8610
    have l8614 := L8 (0) (s 4 + q) (by clear * - hs8613; omega) (by clear * - hs8613; omega)
    have l8615 := L8 (0) (s 4 + q - 1) (by clear * - hs8613; omega) (by clear * - hs8613; omega)
    have A8616 := loc2t (s 5 + q)
    have w8617 := Wc (s 5) (s 5 + q) (by ring)
    have w8618 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j6 j7 j8 p6 p7 p8 g6 g7 g8 hs8579 hs8613 w8617 A8616; rcases A8616 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub8619 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A8620 := loc2t (s 1 + q)
  have w8621 := Wc (s 1) (s 1 + q) (by ring)
  have w8622 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs8623 : ((s 2 + 0 * K) < s 1 + q ∧ s 1 + q < (s 3 + 0 * K)) ∨ s 1 + q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 1 + q ∧ s 1 + q < (s 4 + 0 * K)) ∨ ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) ∨ s 1 + q = (s 5 + 0 * K) ∨ ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j4 j6 j7 j8 p1 p4 p6 p7 p8 p0 g0 g1 g4 g6 g7 g8 w8621 w8622 A8620; rcases A8620 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A8620
  rcases hs8623 with hs8623 | hs8623 | hs8623 | hs8623 | hs8623 | hs8623
  ·
    have l8624 := L2 (0) (s 1 + q) (by clear * - hs8623; omega) (by clear * - hs8623; omega)
    have l8625 := L2 (0) (s 1 + q - 1) (by clear * - hs8623; omega) (by clear * - hs8623; omega)
    have A8626 := loc2t (s 5 + q)
    have w8627 := Wc (s 5) (s 5 + q) (by ring)
    have w8628 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs8629 : ((s 6 + 0 * K) < s 5 + q ∧ s 5 + q < (s 7 + 0 * K)) := by clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j2 j5 j6 j7 j8 k2 p1 p2 p6 p7 p8 p0 g0 g5 g6 g7 g8 w8622 hs8623 l8625 w8627 w8628 A8626; rcases A8626 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8626
    have l8630 := L6 (0) (s 5 + q) (by clear * - hs8629; omega) (by clear * - hs8629; omega)
    have l8631 := L6 (0) (s 5 + q - 1) (by clear * - hs8629; omega) (by clear * - hs8629; omega)
    have A8632 := loc2t (s 2 + q)
    have w8633 := Wc (s 2) (s 2 + q) (by ring)
    have w8634 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8635 : ((s 2 + 0 * K) < s 2 + q ∧ s 2 + q < (s 3 + 0 * K)) := by clear * - m0 m1 m3 m4 m7 m8 hlast j0 j4 j5 j7 j8 p1 p4 p5 p7 p8 p0 g0 g4 g5 g7 g8 w8622 hs8623 l8625 w8628 hs8629 l8631 w8633 A8632; rcases A8632 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8632
    have l8636 := L2 (0) (s 2 + q) (by clear * - hs8635; omega) (by clear * - hs8635; omega)
    have l8637 := L2 (0) (s 2 + q - 1) (by clear * - hs8635; omega) (by clear * - hs8635; omega)
    have A8638 := loc2t (s 0 + q)
    have w8639 := Wc (s 0) (s 0 + q) (by ring)
    have w8640 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs8641 : ((s 2 + 0 * K) < s 0 + q ∧ s 0 + q < (s 3 + 0 * K)) := by clear * - hA m0 m1 m3 m4 m7 m8 hlast hs8629 hs8635; omega
    clear A8638
    have l8642 := L2 (0) (s 0 + q) (by clear * - hs8641; omega) (by clear * - hs8641; omega)
    have l8643 := L2 (0) (s 0 + q - 1) (by clear * - hs8641; omega) (by clear * - hs8641; omega)
    have A8644 := loc2t (s 3 + q)
    have w8645 := Wc (s 3) (s 3 + q) (by ring)
    have w8646 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m3 m4 m7 m8 hlast j0 j4 j5 j7 j8 p1 p3 p4 p5 p7 p8 p0 g0 g4 g5 g7 g8 w8622 l8625 w8628 hs8629 l8631 hs8635 w8646 A8644; rcases A8644 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8647 := L3 (0) (s 1 + q) (by clear * - hs8623; omega) (by clear * - m3 hs8623; omega)
    have l8648 := L2 (0) (s 1 + q - 1) (by clear * - m2 hs8623; omega) (by clear * - hs8623; omega)
    have A8649 := loc2t (s 5 + q)
    have w8650 := Wc (s 5) (s 5 + q) (by ring)
    have w8651 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m3 m4 m5 m6 m7 m8 hlast j0 j2 j4 j6 j7 j8 k2 p1 p2 p4 p5 p6 p7 p8 p0 g0 g4 g6 g7 g8 w8621 w8622 hs8623 l8647 l8648 w8650 w8651 A8649; rcases A8649 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8652 := L3 (0) (s 1 + q) (by clear * - hs8623; omega) (by clear * - hs8623; omega)
    have l8653 := L3 (0) (s 1 + q - 1) (by clear * - hs8623; omega) (by clear * - hs8623; omega)
    have A8654 := loc2t (s 0 + q)
    have w8655 := Wc (s 0) (s 0 + q) (by ring)
    have w8656 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs8657 : s 0 + q = (s 2 + 0 * K) := by clear * - hA m0 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w8622 hs8623 l8653 w8655 w8656 A8654; rcases A8654 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8654
    have l8658 := L2 (0) (s 0 + q) (by clear * - hs8657; omega) (by clear * - m2 hs8657; omega)
    have l8659 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs8657; omega) (by clear * - hs8657; omega)
    have A8660 := loc2t (s 2 + q)
    have w8661 := Wc (s 2) (s 2 + q) (by ring)
    have w8662 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8663 : s 2 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 j0 j1 j2 j3 j4 j7 j8 k2 p1 p2 p3 p4 p7 p8 p0 g1 g3 g4 g7 g8 w8622 l8653 hs8657 w8661 w8662 A8660; rcases A8660 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8660
    have l8664 := L4 (0) (s 2 + q) (by clear * - hs8663; omega) (by clear * - m4 hs8663; omega)
    have l8665 := L3 (0) (s 2 + q - 1) (by clear * - m1 hs8623; omega) (by clear * - hs8663; omega)
    have A8666 := loc2t (s 4 + q)
    have w8667 := Wc (s 4) (s 4 + q) (by ring)
    have w8668 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs8669 : ((s 0 + 1 * K) < s 4 + q ∧ s 4 + q < (s 1 + 1 * K)) := by clear * - hA m2 m4 m5 m6 m7 m8 hlast j1 j3 p3 g1 g3 w8622 hs8623 l8653 hs8657 w8661 hs8663 l8664 w8667 A8666; rcases A8666 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8666
    have l8670 := L0 (1) (s 4 + q) (by clear * - hs8669; omega) (by clear * - hs8669; omega)
    have l8671 := L0 (1) (s 4 + q - 1) (by clear * - hs8669; omega) (by clear * - hs8669; omega)
    have A8672 := loc2t (s 5 + q)
    have w8673 := Wc (s 5) (s 5 + q) (by ring)
    have w8674 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j6 j7 j8 k2 p1 p2 p3 p6 p7 p8 p0 g1 g3 g6 g7 g8 w8622 hs8623 l8653 hs8669 w8673 A8672; rcases A8672 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8675 := L4 (0) (s 1 + q) (by clear * - hs8623; omega) (by clear * - hs8623; omega)
    have l8676 := L4 (0) (s 1 + q - 1) (by clear * - hs8623; omega) (by clear * - hs8623; omega)
    have A8677 := loc2t (s 5 + q)
    have w8678 := Wc (s 5) (s 5 + q) (by ring)
    have w8679 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j2 j4 j6 j7 j8 k4 p1 p2 p4 p5 p6 p7 p8 p0 g0 g2 g6 g7 g8 w8621 w8622 hs8623 l8675 l8676 w8678 w8679 A8677; rcases A8677 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8680 := L5 (0) (s 1 + q) (by clear * - hs8623; omega) (by clear * - m5 hs8623; omega)
    have l8681 := L4 (0) (s 1 + q - 1) (by clear * - m4 hs8623; omega) (by clear * - hs8623; omega)
    have A8682 := loc2t (s 0 + q)
    have w8683 := Wc (s 0) (s 0 + q) (by ring)
    have w8684 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs8685 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m2 m3 m5 m6 m7 m8 hlast j0 j2 j3 j4 j6 j7 j8 k2 k4 p1 p2 p3 p4 p6 p7 p8 p0 g3 g6 g7 g8 w8621 w8622 hs8623 l8680 l8681 w8683 w8684 A8682; rcases A8682 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8682
    have l8686 := L4 (0) (s 0 + q) (by clear * - hs8685; omega) (by clear * - m0 hs8623; omega)
    have l8687 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs8685; omega) (by clear * - hs8685; omega)
    have A8688 := loc2t (s 2 + q)
    have w8689 := Wc (s 2) (s 2 + q) (by ring)
    have w8690 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j3 j6 j7 j8 p2 p3 p6 p7 p8 p0 g3 g6 g7 g8 w8621 hs8623 l8680 w8684 l8687 w8689 w8690 A8688; rcases A8688 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l8691 := L8 (0) (s 1 + q) (by clear * - hs8623; omega) (by clear * - hs8623; omega)
    have l8692 := L8 (0) (s 1 + q - 1) (by clear * - hs8623; omega) (by clear * - hs8623; omega)
    have A8693 := loc2t (s 3 + q)
    have w8694 := Wc (s 3) (s 3 + q) (by ring)
    have w8695 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs8696 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 0 + 1 * K)) := by clear * - hq1 m1 m2 m3 m4 m5 m6 m7 j0 j1 j2 j3 k2 p2 p3 p0 g1 g3 w8622 hs8623 l8692 w8694 A8693; rcases A8693 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A8693
    have l8697 := L8 (0) (s 3 + q) (by clear * - hs8696; omega) (by clear * - hs8696; omega)
    have l8698 := L8 (0) (s 3 + q - 1) (by clear * - hs8696; omega) (by clear * - hs8696; omega)
    have A8699 := loc2t (s 2 + q)
    have w8700 := Wc (s 2) (s 2 + q) (by ring)
    have w8701 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs8702 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 0 + 1 * K)) := by clear * - m1 m2 hs8623 hs8696; omega
    clear A8699
    have l8703 := L8 (0) (s 2 + q) (by clear * - hs8702; omega) (by clear * - hs8702; omega)
    have l8704 := L8 (0) (s 2 + q - 1) (by clear * - hs8702; omega) (by clear * - hs8702; omega)
    have A8705 := loc2t (s 5 + q)
    have w8706 := Wc (s 5) (s 5 + q) (by ring)
    have w8707 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j6 j7 j8 p1 p6 p7 p8 g6 g7 g8 w8622 hs8623 l8692 w8706 A8705; rcases A8705 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
