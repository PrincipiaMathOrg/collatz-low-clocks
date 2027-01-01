import Collatz.Community.Ledger.J9CycleWordsBase

/-!
# `J = 9` cycle words: generated case analysis, part 3

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
---+-+---, ---+-+--+, ---+-+-+-, ---+-+-++, ---+-++--, ---+-++-+, ---+-+++-, ---+-++++, ---++----, ---++---+, ---++--+-, ---++--++, ---++-+--, ---++-+-+, ---++-++-, ---++-+++, ---+++---, ---+++--+, ---+++-+-, ---+++-++ of the labels `(v 0, …, v 8)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J9CycleWords

set_option maxHeartbeats 4000000

theorem sub947 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A948 := loc2t (s 3 + q)
  have w949 := Wc (s 3) (s 3 + q) (by ring)
  have w950 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs951 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 j8 k4 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g3 g6 g7 g8 w949 w950 A948; rcases A948 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A948
  rcases hs951 with hs951 | hs951
  ·
    have l952 := L4 (0) (s 3 + q) (by clear * - hs951; omega) (by clear * - hs951; omega)
    have l953 := L4 (0) (s 3 + q - 1) (by clear * - hs951; omega) (by clear * - hs951; omega)
    have A954 := loc2t (s 5 + q)
    have w955 := Wc (s 5) (s 5 + q) (by ring)
    have w956 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j0 j1 j2 j4 j6 j7 j8 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g0 g1 g2 g6 g7 g8 w950 hs951 l953 w955 w956 A954; rcases A954 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l957 := L1 (1) (s 3 + q) (by clear * - hs951; omega) (by clear * - hs951; omega)
    have l958 := L1 (1) (s 3 + q - 1) (by clear * - hs951; omega) (by clear * - hs951; omega)
    have A959 := loc2t (s 0 + q)
    have w960 := Wc (s 0) (s 0 + q) (by ring)
    have w961 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs951 w961 A959; rcases A959 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub962 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A963 := loc2t (s 8 + q)
  have w964 := Wc (s 8) (s 8 + q) (by ring)
  have w965 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
  have hs966 : ((s 0 + 1 * K) < s 8 + q ∧ s 8 + q < (s 1 + 1 * K)) ∨ s 8 + q = (s 3 + 1 * K) ∨ ((s 3 + 1 * K) < s 8 + q ∧ s 8 + q < (s 4 + 1 * K)) ∨ ((s 4 + 1 * K) < s 8 + q ∧ s 8 + q < (s 5 + 1 * K)) ∨ s 8 + q = (s 5 + 1 * K) ∨ ((s 6 + 1 * K) < s 8 + q ∧ s 8 + q < (s 7 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j6 j7 j8 p1 p2 p4 p6 p7 p8 p0 g0 g1 g2 g4 g6 g7 g8 w964 w965 A963; rcases A963 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A963
  rcases hs966 with hs966 | hs966 | hs966 | hs966 | hs966 | hs966
  ·
    have l967 := L0 (1) (s 8 + q) (by clear * - hs966; omega) (by clear * - hs966; omega)
    have l968 := L0 (1) (s 8 + q - 1) (by clear * - hs966; omega) (by clear * - hs966; omega)
    have A969 := loc2t (s 3 + q)
    have w970 := Wc (s 3) (s 3 + q) (by ring)
    have w971 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs972 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 k4 p1 p2 p3 p4 p6 p7 p8 p0 g1 g2 g3 g6 g7 w964 w965 hs966 l967 l968 w970 w971 A969; rcases A969 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A969
    have l973 := L4 (0) (s 3 + q) (by clear * - hs972; omega) (by clear * - hs972; omega)
    have l974 := L4 (0) (s 3 + q - 1) (by clear * - hs972; omega) (by clear * - hs972; omega)
    have A975 := loc2t (s 4 + q)
    have w976 := Wc (s 4) (s 4 + q) (by ring)
    have w977 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs978 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - m1 m2 m5 m6 m7 m8 hlast j0 j1 j2 j6 j7 k1 p1 p2 p3 p6 p7 p8 p0 g1 g2 g6 g7 w965 hs966 l968 w971 hs972 l974 w976 A975; rcases A975 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A975
    have l979 := L4 (0) (s 4 + q) (by clear * - hs978; omega) (by clear * - hs978; omega)
    have l980 := L4 (0) (s 4 + q - 1) (by clear * - hs978; omega) (by clear * - hs978; omega)
    have A981 := loc2t (s 1 + q)
    have w982 := Wc (s 1) (s 1 + q) (by ring)
    have w983 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m5 m6 m7 m8 hlast j1 j2 p2 p3 g1 g2 hs966 w971 l974 hs978 w983 A981; rcases A981 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l984 := L3 (1) (s 8 + q) (by clear * - hs966; omega) (by clear * - m3 hs966; omega)
    have l985 := L2 (1) (s 8 + q - 1) (by clear * - m2 hs966; omega) (by clear * - hs966; omega)
    have A986 := loc2t (s 3 + q)
    have w987 := Wc (s 3) (s 3 + q) (by ring)
    have w988 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m8 hlast j0 j1 j2 j4 j5 k4 p1 p2 p3 p4 p5 p8 p0 g0 g1 g2 g5 w964 w965 hs966 l984 l985 w987 w988 A986; rcases A986 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l989 := L3 (1) (s 8 + q) (by clear * - hs966; omega) (by clear * - hs966; omega)
    have l990 := L3 (1) (s 8 + q - 1) (by clear * - hs966; omega) (by clear * - hs966; omega)
    have A991 := loc2t (s 2 + q)
    have w992 := Wc (s 2) (s 2 + q) (by ring)
    have w993 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m4 m5 m6 m8 hlast j0 j1 j2 j4 j5 j7 k4 p1 p2 p4 p5 p7 p8 p0 g0 g1 g2 g5 g7 w964 w965 hs966 l989 l990 w992 A991; rcases A991 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l994 := L4 (1) (s 8 + q) (by clear * - hs966; omega) (by clear * - hs966; omega)
    have l995 := L4 (1) (s 8 + q - 1) (by clear * - hs966; omega) (by clear * - hs966; omega)
    have A996 := loc2t (s 2 + q)
    have w997 := Wc (s 2) (s 2 + q) (by ring)
    have w998 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m5 m6 m8 hlast j0 j1 j2 j5 j6 k6 p1 p2 p5 p6 p8 p0 g0 g1 g2 g5 w964 w965 hs966 l994 l995 w997 A996; rcases A996 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l999 := L5 (1) (s 8 + q) (by clear * - hs966; omega) (by clear * - m5 hs966; omega)
    have l1000 := L4 (1) (s 8 + q - 1) (by clear * - m4 hs966; omega) (by clear * - hs966; omega)
    have A1001 := loc2t (s 3 + q)
    have w1002 := Wc (s 3) (s 3 + q) (by ring)
    have w1003 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1004 : ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j6 k6 p1 p2 p3 p6 p0 g0 g1 g2 w964 hs966 l999 w1003 A1001; rcases A1001 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1001
    have l1005 := L7 (0) (s 3 + q) (by clear * - hs1004; omega) (by clear * - hs1004; omega)
    have l1006 := L7 (0) (s 3 + q - 1) (by clear * - hs1004; omega) (by clear * - hs1004; omega)
    have A1007 := loc2t (s 4 + q)
    have w1008 := Wc (s 4) (s 4 + q) (by ring)
    have w1009 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1010 : ((s 7 + 0 * K) < s 4 + q ∧ s 4 + q < (s 8 + 0 * K)) := by clear * - hq1 m3 m4 hs966 hs1004; omega
    clear A1007
    have l1011 := L7 (0) (s 4 + q) (by clear * - hs1010; omega) (by clear * - hs1010; omega)
    have l1012 := L7 (0) (s 4 + q - 1) (by clear * - hs1010; omega) (by clear * - hs1010; omega)
    have A1013 := loc2t (s 5 + q)
    have w1014 := Wc (s 5) (s 5 + q) (by ring)
    have w1015 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j2 p1 p2 p3 p0 g0 g1 g2 w964 hs966 l999 w1003 l1006 hs1010 w1014 A1013; rcases A1013 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1016 := L6 (1) (s 8 + q) (by clear * - hs966; omega) (by clear * - hs966; omega)
    have l1017 := L6 (1) (s 8 + q - 1) (by clear * - hs966; omega) (by clear * - hs966; omega)
    have A1018 := loc2t (s 2 + q)
    have w1019 := Wc (s 2) (s 2 + q) (by ring)
    have w1020 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j7 k7 p1 p2 p7 p0 g0 g1 g2 w964 hs966 l1016 w1019 A1018; rcases A1018 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1021 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1022 := loc2t (s 3 + q)
  have w1023 := Wc (s 3) (s 3 + q) (by ring)
  have w1024 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1025 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) ∨ s 3 + q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j6 j8 k4 p1 p2 p3 p6 p8 p0 g1 g2 g3 g4 g6 g8 w1023 w1024 A1022; rcases A1022 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1022
  rcases hs1025 with hs1025 | hs1025 | hs1025 | hs1025 | hs1025 | hs1025
  ·
    have l1026 := L4 (0) (s 3 + q) (by clear * - hs1025; omega) (by clear * - hs1025; omega)
    have l1027 := L4 (0) (s 3 + q - 1) (by clear * - hs1025; omega) (by clear * - hs1025; omega)
    have A1028 := loc2t (s 7 + q)
    have w1029 := Wc (s 7) (s 7 + q) (by ring)
    have w1030 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1031 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j0 j1 j2 j4 j7 j8 k4 p1 p2 p3 p4 p8 p0 g0 g1 g2 g7 g8 w1024 hs1025 l1027 w1029 w1030 A1028; rcases A1028 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1028
    have l1032 := L8 (0) (s 7 + q) (by clear * - hs1031; omega) (by clear * - hs1031; omega)
    have l1033 := L8 (0) (s 7 + q - 1) (by clear * - hs1031; omega) (by clear * - hs1031; omega)
    have A1034 := loc2t (s 0 + q)
    have w1035 := Wc (s 0) (s 0 + q) (by ring)
    have w1036 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 m7 j0 j1 j2 p1 p2 p3 g0 g1 g2 w1023 w1024 hs1025 l1026 l1027 hs1031 w1036 A1034; rcases A1034 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1037 := L5 (0) (s 3 + q) (by clear * - hs1025; omega) (by clear * - m5 hs1025; omega)
    have l1038 := L4 (0) (s 3 + q - 1) (by clear * - m4 hs1025; omega) (by clear * - hs1025; omega)
    have A1039 := loc2t (s 7 + q)
    have w1040 := Wc (s 7) (s 7 + q) (by ring)
    have w1041 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 m7 m8 hlast j0 j1 j2 j4 j6 j8 k4 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g6 g8 w1023 w1024 hs1025 l1037 l1038 w1040 w1041 A1039; rcases A1039 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1042 := L5 (0) (s 3 + q) (by clear * - hs1025; omega) (by clear * - hs1025; omega)
    have l1043 := L5 (0) (s 3 + q - 1) (by clear * - hs1025; omega) (by clear * - hs1025; omega)
    have A1044 := loc2t (s 0 + q)
    have w1045 := Wc (s 0) (s 0 + q) (by ring)
    have w1046 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k4 p1 p2 p3 p4 p5 g1 g2 g3 g5 w1024 hs1025 l1043 w1046 A1044; rcases A1044 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1047 := L6 (0) (s 3 + q) (by clear * - hs1025; omega) (by clear * - hs1025; omega)
    have l1048 := L6 (0) (s 3 + q - 1) (by clear * - hs1025; omega) (by clear * - hs1025; omega)
    have A1049 := loc2t (s 7 + q)
    have w1050 := Wc (s 7) (s 7 + q) (by ring)
    have w1051 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j4 j6 j8 k6 p1 p2 p3 p4 p6 p7 p8 p0 g0 g1 g2 g4 g8 w1023 w1024 hs1025 l1047 l1048 w1050 w1051 A1049; rcases A1049 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1052 := L7 (0) (s 3 + q) (by clear * - hs1025; omega) (by clear * - m7 hs1025; omega)
    have l1053 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs1025; omega) (by clear * - hs1025; omega)
    have A1054 := loc2t (s 0 + q)
    have w1055 := Wc (s 0) (s 0 + q) (by ring)
    have w1056 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1057 : s 0 + q = (s 4 + 0 * K) := by clear * - hA m0 m1 m2 m3 m7 m8 hlast j0 j1 j2 j4 j5 j6 j8 k4 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g2 g5 g8 w1023 w1024 hs1025 l1052 l1053 w1055 w1056 A1054; rcases A1054 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1054
    have l1058 := L4 (0) (s 0 + q) (by clear * - hs1057; omega) (by clear * - m4 hs1057; omega)
    have l1059 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1057; omega) (by clear * - hs1057; omega)
    have A1060 := loc2t (s 1 + q)
    have w1061 := Wc (s 1) (s 1 + q) (by ring)
    have w1062 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m7 m8 hlast j0 j1 j2 j4 j5 j8 k4 p1 p2 p3 p4 p5 p8 p0 g1 g2 g5 g8 w1023 w1024 hs1025 l1052 l1053 hs1057 w1061 w1062 A1060; rcases A1060 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1063 := L1 (1) (s 3 + q) (by clear * - hs1025; omega) (by clear * - hs1025; omega)
    have l1064 := L1 (1) (s 3 + q - 1) (by clear * - hs1025; omega) (by clear * - hs1025; omega)
    have A1065 := loc2t (s 0 + q)
    have w1066 := Wc (s 0) (s 0 + q) (by ring)
    have w1067 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 p1 p3 g0 g1 w1024 hs1025 l1064 w1067 A1065; rcases A1065 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1068 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1069 := loc2t (s 0 + q)
  have w1070 := Wc (s 0) (s 0 + q) (by ring)
  have w1071 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1072 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j4 j5 j6 j7 j8 k4 k6 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g2 g5 g7 g8 w1070 w1071 A1069; rcases A1069 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1069
  rcases hs1072 with hs1072 | hs1072 | hs1072 | hs1072 | hs1072
  ·
    have l1073 := L0 (0) (s 0 + q) (by clear * - hs1072; omega) (by clear * - hs1072; omega)
    have l1074 := L0 (0) (s 0 + q - 1) (by clear * - hs1072; omega) (by clear * - hs1072; omega)
    have A1075 := loc2t (s 6 + q)
    have w1076 := Wc (s 6) (s 6 + q) (by ring)
    have w1077 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1078 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j7 j8 p7 p8 p0 g7 g8 w1071 hs1072 l1074 w1076 A1075; rcases A1075 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1075
    have l1079 := L6 (0) (s 6 + q) (by clear * - hs1072; omega) (by clear * - hs1078; omega)
    have l1080 := L6 (0) (s 6 + q - 1) (by clear * - hs1072; omega) (by clear * - hs1078; omega)
    have A1081 := loc2t (s 1 + q)
    have w1082 := Wc (s 1) (s 1 + q) (by ring)
    have w1083 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m5 m7 m8 hlast j7 j8 p1 p7 p8 p0 g7 g8 w1071 hs1072 l1074 hs1078 w1083 A1081; rcases A1081 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1084 := L1 (0) (s 0 + q) (by clear * - hs1072; omega) (by clear * - m1 hs1072; omega)
    have l1085 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs1072; omega)
    have A1086 := loc2t (s 6 + q)
    have w1087 := Wc (s 6) (s 6 + q) (by ring)
    have w1088 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1089 : ((s 6 + 0 * K) < s 6 + q ∧ s 6 + q < (s 7 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j7 j8 p7 p8 p0 g7 g8 w1071 hs1072 l1085 w1087 A1086; rcases A1086 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1086
    have l1090 := L6 (0) (s 6 + q) (by clear * - hs1089; omega) (by clear * - hs1089; omega)
    have l1091 := L6 (0) (s 6 + q - 1) (by clear * - hs1089; omega) (by clear * - hs1089; omega)
    have A1092 := loc2t (s 1 + q)
    have w1093 := Wc (s 1) (s 1 + q) (by ring)
    have w1094 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m4 m5 m7 m8 hlast j7 j8 p1 p7 p8 p0 g7 g8 w1071 hs1072 l1085 hs1089 w1094 A1092; rcases A1092 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1095 := L4 (0) (s 0 + q) (by clear * - hs1072; omega) (by clear * - m4 hs1072; omega)
    have l1096 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1072; omega) (by clear * - hs1072; omega)
    have A1097 := loc2u (s 0 - q)
    have w1098 := Wc (s 0 - q) (s 0) (by ring)
    have w1099 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1100 : s 0 - q = (s 6 - 1 * K) := by clear * - hq1 hA m4 m5 j0 j1 j2 j5 j6 j7 j8 k6 p1 p2 p5 p6 p7 p8 p0 g1 g2 g5 g7 g8 w1070 hs1072 l1095 w1098 w1099 A1097; rcases A1097 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1097
    have l1101 := L6 (-1) (s 0 - q) (by clear * - hs1100; omega) (by clear * - m6 hs1100; omega)
    have l1102 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1100; omega) (by clear * - hs1100; omega)
    have A1103 := loc2t (s 2 + q)
    have w1104 := Wc (s 2) (s 2 + q) (by ring)
    have w1105 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 j1 j2 j7 j8 p1 p2 p7 p8 p0 g1 g2 g7 g8 w1070 hs1072 l1095 w1098 w1099 hs1100 l1101 l1102 w1104 A1103; rcases A1103 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1106 := L6 (0) (s 0 + q) (by clear * - hs1072; omega) (by clear * - m6 hs1072; omega)
    have l1107 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1072; omega) (by clear * - hs1072; omega)
    have A1108 := loc2t (s 1 + q)
    have w1109 := Wc (s 1) (s 1 + q) (by ring)
    have w1110 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1111 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j7 j8 p1 p7 p8 g1 g7 g8 w1070 hs1072 l1106 w1109 A1108; rcases A1108 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1108
    have l1112 := L6 (0) (s 1 + q) (by clear * - hs1111; omega) (by clear * - hs1111; omega)
    have l1113 := L6 (0) (s 1 + q - 1) (by clear * - hs1111; omega) (by clear * - hs1111; omega)
    have A1114 := loc2t (s 2 + q)
    have w1115 := Wc (s 2) (s 2 + q) (by ring)
    have w1116 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j1 j2 j7 j8 p1 p2 p7 p8 g1 g2 g7 g8 w1070 hs1072 l1106 hs1111 w1115 A1114; rcases A1114 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1117 := L8 (0) (s 0 + q) (by clear * - hs1072; omega) (by clear * - hs1072; omega)
    have l1118 := L8 (0) (s 0 + q - 1) (by clear * - hs1072; omega) (by clear * - hs1072; omega)
    have A1119 := loc2t (s 1 + q)
    have w1120 := Wc (s 1) (s 1 + q) (by ring)
    have w1121 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 p1 p0 g0 g1 hs1072 w1120 A1119; rcases A1119 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1122 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1123 := loc2t (s 6 + q)
  have w1124 := Wc (s 6) (s 6 + q) (by ring)
  have w1125 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
  have hs1126 : ((s 7 + 0 * K) < s 6 + q ∧ s 6 + q < (s 8 + 0 * K)) ∨ ((s 3 + 1 * K) < s 6 + q ∧ s 6 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j7 j8 k4 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g2 g5 g6 g7 g8 w1124 w1125 A1123; rcases A1123 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1123
  rcases hs1126 with hs1126 | hs1126
  ·
    have l1127 := L7 (0) (s 6 + q) (by clear * - hs1126; omega) (by clear * - hs1126; omega)
    have l1128 := L7 (0) (s 6 + q - 1) (by clear * - hs1126; omega) (by clear * - hs1126; omega)
    have A1129 := loc2t (s 3 + q)
    have w1130 := Wc (s 3) (s 3 + q) (by ring)
    have w1131 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1132 : ((s 4 + 0 * K) < s 3 + q ∧ s 3 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j3 j4 j8 k4 p1 p2 p3 p4 p6 p8 p0 g0 g1 g2 g3 g8 w1124 w1125 hs1126 l1127 l1128 w1130 w1131 A1129; rcases A1129 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1129
    have l1133 := L4 (0) (s 3 + q) (by clear * - hs1132; omega) (by clear * - hs1132; omega)
    have l1134 := L4 (0) (s 3 + q - 1) (by clear * - hs1132; omega) (by clear * - hs1132; omega)
    have A1135 := loc2t (s 0 + q)
    have w1136 := Wc (s 0) (s 0 + q) (by ring)
    have w1137 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m5 m6 m8 hlast j0 j1 j2 p1 p2 p3 g0 g1 g2 hs1126 w1130 w1131 hs1132 l1133 l1134 w1137 A1135; rcases A1135 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1138 := L3 (1) (s 6 + q) (by clear * - hs1126; omega) (by clear * - hs1126; omega)
    have l1139 := L3 (1) (s 6 + q - 1) (by clear * - hs1126; omega) (by clear * - hs1126; omega)
    have A1140 := loc2t (s 0 + q)
    have w1141 := Wc (s 0) (s 0 + q) (by ring)
    have w1142 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m6 m7 m8 hlast j0 j4 j5 j7 j8 k4 p4 p5 p7 p8 p0 g5 g7 g8 w1124 hs1126 l1138 w1141 w1142 A1140; rcases A1140 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1143 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1144 := loc2t (s 0 + q)
  have w1145 := Wc (s 0) (s 0 + q) (by ring)
  have w1146 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1147 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ ((s 6 + 0 * K) < s 0 + q ∧ s 0 + q < (s 7 + 0 * K)) ∨ s 0 + q = (s 7 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j4 j5 j6 j7 j8 k1 k4 k7 p1 p2 p4 p5 p6 p7 p8 p0 g1 g2 g5 g6 g8 w1145 w1146 A1144; rcases A1144 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1144
  rcases hs1147 with hs1147 | hs1147 | hs1147 | hs1147 | hs1147 | hs1147
  ·
    have l1148 := L0 (0) (s 0 + q) (by clear * - hs1147; omega) (by clear * - hs1147; omega)
    have l1149 := L0 (0) (s 0 + q - 1) (by clear * - hs1147; omega) (by clear * - hs1147; omega)
    have A1150 := loc2t (s 4 + q)
    have w1151 := Wc (s 4) (s 4 + q) (by ring)
    have w1152 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1153 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 p0 g5 g6 g8 w1146 hs1147 l1149 w1151 A1150; rcases A1150 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1150
    have l1154 := L4 (0) (s 4 + q) (by clear * - hs1147; omega) (by clear * - hs1153; omega)
    have l1155 := L4 (0) (s 4 + q - 1) (by clear * - hs1147; omega) (by clear * - hs1153; omega)
    have A1156 := loc2t (s 1 + q)
    have w1157 := Wc (s 1) (s 1 + q) (by ring)
    have w1158 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m5 m6 m7 m8 hlast j0 j5 j6 j7 j8 k7 p1 p5 p6 p7 p8 p0 g5 g6 g8 w1146 hs1147 l1149 hs1153 w1158 A1156; rcases A1156 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1159 := L1 (0) (s 0 + q) (by clear * - hs1147; omega) (by clear * - m1 hs1147; omega)
    have l1160 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs1147; omega)
    have A1161 := loc2t (s 4 + q)
    have w1162 := Wc (s 4) (s 4 + q) (by ring)
    have w1163 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1164 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j5 j6 j7 j8 k7 p5 p6 p7 p8 p0 g5 g6 g8 w1146 hs1147 l1160 w1162 A1161; rcases A1161 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1161
    have l1165 := L4 (0) (s 4 + q) (by clear * - hs1164; omega) (by clear * - hs1164; omega)
    have l1166 := L4 (0) (s 4 + q - 1) (by clear * - hs1164; omega) (by clear * - hs1164; omega)
    have A1167 := loc2t (s 1 + q)
    have w1168 := Wc (s 1) (s 1 + q) (by ring)
    have w1169 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hA m1 m2 m3 m5 m6 m7 m8 hlast j0 j5 j6 j7 j8 k7 p1 p5 p6 p7 p8 p0 g5 g6 g8 w1146 hs1147 l1160 hs1164 w1169 A1167; rcases A1167 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1170 := L4 (0) (s 0 + q) (by clear * - hs1147; omega) (by clear * - m4 hs1147; omega)
    have l1171 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1147; omega) (by clear * - hs1147; omega)
    have A1172 := loc2t (s 2 + q)
    have w1173 := Wc (s 2) (s 2 + q) (by ring)
    have w1174 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1175 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j5 j6 j7 j8 k7 p1 p2 p5 p6 p7 p8 p0 g1 g2 g5 g6 g8 w1145 hs1147 l1170 w1173 w1174 A1172; rcases A1172 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1172
    have l1176 := L7 (0) (s 2 + q) (by clear * - hs1175; omega) (by clear * - hs1175; omega)
    have l1177 := L7 (0) (s 2 + q - 1) (by clear * - hs1175; omega) (by clear * - hs1175; omega)
    have A1178 := loc2t (s 1 + q)
    have w1179 := Wc (s 1) (s 1 + q) (by ring)
    have w1180 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1181 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m8 hlast j1 j2 j5 j6 p1 p2 p5 p6 g1 g2 g5 g6 w1145 hs1147 l1170 w1173 hs1175 l1176 w1179 w1180 A1178; rcases A1178 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1178
    have l1182 := L4 (0) (s 1 + q) (by clear * - hs1181; omega) (by clear * - hs1181; omega)
    have l1183 := L4 (0) (s 1 + q - 1) (by clear * - hs1181; omega) (by clear * - hs1181; omega)
    have A1184 := loc2t (s 3 + q)
    have w1185 := Wc (s 3) (s 3 + q) (by ring)
    have w1186 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1187 : s 3 + q = (s 8 + 0 * K) := by clear * - m2 m3 m5 m6 m8 hlast j0 j1 j2 j5 j6 j7 k7 p1 p2 p3 p5 p6 p7 g1 g2 g5 g6 w1145 w1146 hs1147 l1170 l1171 w1173 hs1175 l1176 hs1181 w1185 w1186 A1184; rcases A1184 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1184
    have l1188 := L8 (0) (s 3 + q) (by clear * - hs1187; omega) (by clear * - hq1 m3 hs1147; omega)
    have l1189 := L7 (0) (s 3 + q - 1) (by clear * - m2 hs1175; omega) (by clear * - hs1187; omega)
    have A1190 := loc2t (s 4 + q)
    have w1191 := Wc (s 4) (s 4 + q) (by ring)
    have w1192 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m2 m3 m5 m6 j0 j1 j2 j5 j6 j7 k7 p1 p2 p4 p5 p6 p7 p0 g1 g2 g5 g6 w1146 hs1147 l1171 w1173 hs1175 l1176 hs1181 w1191 w1192 A1190; rcases A1190 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1193 := L6 (0) (s 0 + q) (by clear * - hs1147; omega) (by clear * - hs1147; omega)
    have l1194 := L6 (0) (s 0 + q - 1) (by clear * - hs1147; omega) (by clear * - hs1147; omega)
    have A1195 := loc2t (s 2 + q)
    have w1196 := Wc (s 2) (s 2 + q) (by ring)
    have w1197 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 j0 j1 j2 j7 k7 p1 p2 p7 p0 g0 g1 g2 w1146 hs1147 l1194 w1196 A1195; rcases A1195 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1198 := L7 (0) (s 0 + q) (by clear * - hs1147; omega) (by clear * - m7 hs1147; omega)
    have l1199 := L6 (0) (s 0 + q - 1) (by clear * - m6 hs1147; omega) (by clear * - hs1147; omega)
    have A1200 := loc2t (s 1 + q)
    have w1201 := Wc (s 1) (s 1 + q) (by ring)
    have w1202 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1203 : ((s 7 + 0 * K) < s 1 + q ∧ s 1 + q < (s 8 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 p1 p0 g0 g1 hs1147 w1201 A1200; rcases A1200 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1200
    have l1204 := L7 (0) (s 1 + q) (by clear * - hs1203; omega) (by clear * - hs1203; omega)
    have l1205 := L7 (0) (s 1 + q - 1) (by clear * - hs1203; omega) (by clear * - hs1203; omega)
    have A1206 := loc2t (s 2 + q)
    have w1207 := Wc (s 2) (s 2 + q) (by ring)
    have w1208 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 m6 j0 j1 j2 j7 k7 p1 p2 p7 p0 g0 g1 g2 w1146 hs1147 l1199 hs1203 w1207 A1206; rcases A1206 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1209 := L8 (0) (s 0 + q) (by clear * - hs1147; omega) (by clear * - hs1147; omega)
    have l1210 := L8 (0) (s 0 + q - 1) (by clear * - hs1147; omega) (by clear * - hs1147; omega)
    have A1211 := loc2t (s 1 + q)
    have w1212 := Wc (s 1) (s 1 + q) (by ring)
    have w1213 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 j0 j1 p1 p0 g0 g1 hs1147 w1212 A1211; rcases A1211 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1214 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1215 := loc2t (s 7 + q)
  have w1216 := Wc (s 7) (s 7 + q) (by ring)
  have w1217 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
  have hs1218 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) ∨ ((s 3 + 1 * K) < s 7 + q ∧ s 7 + q < (s 4 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 j5 j6 j7 j8 k4 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g2 g5 g6 g7 g8 w1216 w1217 A1215; rcases A1215 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1215
  rcases hs1218 with hs1218 | hs1218
  ·
    have l1219 := L8 (0) (s 7 + q) (by clear * - hs1218; omega) (by clear * - hs1218; omega)
    have l1220 := L8 (0) (s 7 + q - 1) (by clear * - hs1218; omega) (by clear * - hs1218; omega)
    have A1221 := loc2t (s 4 + q)
    have w1222 := Wc (s 4) (s 4 + q) (by ring)
    have w1223 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1224 : ((s 4 + 0 * K) < s 4 + q ∧ s 4 + q < (s 5 + 0 * K)) := by clear * - hA m0 m1 m2 m3 m4 m5 m6 j5 j6 j7 p5 p6 p7 g5 g6 g7 w1216 hs1218 l1219 w1222 A1221; rcases A1221 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1221
    have l1225 := L4 (0) (s 4 + q) (by clear * - hs1224; omega) (by clear * - hs1224; omega)
    have l1226 := L4 (0) (s 4 + q - 1) (by clear * - hs1224; omega) (by clear * - hs1224; omega)
    have A1227 := loc2t (s 0 + q)
    have w1228 := Wc (s 0) (s 0 + q) (by ring)
    have w1229 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m5 m6 m7 j5 j6 j7 p5 p6 p7 p0 g5 g6 g7 w1216 hs1218 l1219 hs1224 w1229 A1227; rcases A1227 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1230 := L3 (1) (s 7 + q) (by clear * - hs1218; omega) (by clear * - hs1218; omega)
    have l1231 := L3 (1) (s 7 + q - 1) (by clear * - hs1218; omega) (by clear * - hs1218; omega)
    have A1232 := loc2t (s 0 + q)
    have w1233 := Wc (s 0) (s 0 + q) (by ring)
    have w1234 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1235 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 m0 m1 m2 m7 m8 hlast j0 j4 j5 j6 j7 k4 p4 p5 p6 p7 g5 g6 g7 w1216 hs1218 l1230 w1233 w1234 A1232; rcases A1232 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1232
    have l1236 := L4 (0) (s 0 + q) (by clear * - hs1235; omega) (by clear * - m4 hs1235; omega)
    have l1237 := L3 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs1218; omega) (by clear * - hs1235; omega)
    have A1238 := loc2t (s 1 + q)
    have w1239 := Wc (s 1) (s 1 + q) (by ring)
    have w1240 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m7 m8 hlast j0 j1 j4 j5 j6 j7 j8 k4 p1 p4 p5 p6 p7 p8 p0 g1 g5 g6 g7 g8 w1216 hs1218 l1230 w1239 A1238; rcases A1238 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1241 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1242 := loc2t (s 0 + q)
  have w1243 := Wc (s 0) (s 0 + q) (by ring)
  have w1244 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1245 : s 0 + q = (s 4 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k4 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g5 g6 g7 g8 w1243 w1244 A1242; rcases A1242 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1242
  have l1246 := L4 (0) (s 0 + q) (by clear * - hs1245; omega) (by clear * - m4 hs1245; omega)
  have l1247 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1245; omega) (by clear * - hs1245; omega)
  have A1248 := loc2t (s 1 + q)
  have w1249 := Wc (s 1) (s 1 + q) (by ring)
  have w1250 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1251 : ((s 4 + 0 * K) < s 1 + q ∧ s 1 + q < (s 5 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j1 j5 j6 j7 j8 p1 p5 p6 p7 p8 g1 g5 g6 g7 g8 w1243 hs1245 l1246 w1249 A1248; rcases A1248 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1248
  have l1252 := L4 (0) (s 1 + q) (by clear * - hs1251; omega) (by clear * - hs1251; omega)
  have l1253 := L4 (0) (s 1 + q - 1) (by clear * - hs1251; omega) (by clear * - hs1251; omega)
  have A1254 := loc2t (s 2 + q)
  have w1255 := Wc (s 2) (s 2 + q) (by ring)
  have w1256 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m1 m2 m3 j1 j2 j5 j6 j7 j8 p1 p2 p5 p6 p7 p8 g1 g2 g5 g6 g7 g8 w1243 hs1245 l1246 w1255 A1254; rcases A1254 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1257 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1258 := loc2t (s 3 + q)
  have w1259 := Wc (s 3) (s 3 + q) (by ring)
  have w1260 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1261 : ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j5 j6 j7 j8 p1 p2 p3 p5 p6 p7 p8 p0 g0 g1 g2 g3 g5 g6 g7 g8 w1259 w1260 A1258; rcases A1258 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1258
  have l1262 := L1 (1) (s 3 + q) (by clear * - hs1261; omega) (by clear * - hs1261; omega)
  have l1263 := L1 (1) (s 3 + q - 1) (by clear * - hs1261; omega) (by clear * - hs1261; omega)
  have A1264 := loc2t (s 0 + q)
  have w1265 := Wc (s 0) (s 0 + q) (by ring)
  have w1266 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs1261 w1266 A1264; rcases A1264 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1267 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1268 := loc2t (s 3 + q)
  have w1269 := Wc (s 3) (s 3 + q) (by ring)
  have w1270 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1271 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j7 p1 p2 p3 p4 p6 p7 p0 g0 g1 g2 g3 g4 g6 g7 w1269 w1270 A1268; rcases A1268 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1268
  rcases hs1271 with hs1271 | hs1271 | hs1271 | hs1271 | hs1271
  ·
    have l1272 := L5 (0) (s 3 + q) (by clear * - hs1271; omega) (by clear * - hs1271; omega)
    have l1273 := L5 (0) (s 3 + q - 1) (by clear * - hs1271; omega) (by clear * - hs1271; omega)
    have A1274 := loc2t (s 0 + q)
    have w1275 := Wc (s 0) (s 0 + q) (by ring)
    have w1276 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g1 g2 g3 g4 w1270 hs1271 l1273 w1276 A1274; rcases A1274 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1277 := L6 (0) (s 3 + q) (by clear * - hs1271; omega) (by clear * - hs1271; omega)
    have l1278 := L6 (0) (s 3 + q - 1) (by clear * - hs1271; omega) (by clear * - hs1271; omega)
    have A1279 := loc2t (s 8 + q)
    have w1280 := Wc (s 8) (s 8 + q) (by ring)
    have w1281 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j3 j4 j7 p1 p2 p3 p4 p7 p8 p0 g0 g1 g2 g3 g4 g7 w1269 w1270 hs1271 l1277 l1278 w1280 w1281 A1279; rcases A1279 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1282 := L7 (0) (s 3 + q) (by clear * - hs1271; omega) (by clear * - hs1271; omega)
    have l1283 := L7 (0) (s 3 + q - 1) (by clear * - hs1271; omega) (by clear * - hs1271; omega)
    have A1284 := loc2t (s 4 + q)
    have w1285 := Wc (s 4) (s 4 + q) (by ring)
    have w1286 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1287 : s 4 + q = (s 8 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m6 m8 hlast j0 j1 j5 j6 j7 p1 p3 p4 p5 p6 p7 p0 g0 g1 g5 g6 g7 w1269 w1270 hs1271 l1282 l1283 w1285 w1286 A1284; rcases A1284 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1284
    have l1288 := L8 (0) (s 4 + q) (by clear * - hs1287; omega) (by clear * - m8 hlast hs1287; omega)
    have l1289 := L7 (0) (s 4 + q - 1) (by clear * - m3 hs1271; omega) (by clear * - hs1287; omega)
    have A1290 := loc2t (s 8 + q)
    have w1291 := Wc (s 8) (s 8 + q) (by ring)
    have w1292 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m4 m5 m6 m8 hlast j0 j1 j2 p1 p2 p3 p8 p0 g0 g1 g2 w1269 w1270 hs1271 l1282 l1283 hs1287 w1291 w1292 A1290; rcases A1290 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1293 := L8 (0) (s 3 + q) (by clear * - hs1271; omega) (by clear * - m8 hlast hs1271; omega)
    have l1294 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1271; omega) (by clear * - hs1271; omega)
    have A1295 := loc2t (s 4 + q)
    have w1296 := Wc (s 4) (s 4 + q) (by ring)
    have w1297 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1298 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 0 + 1 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j4 p1 p2 p4 p0 g0 g1 g2 g4 w1269 hs1271 l1293 w1296 A1295; rcases A1295 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1295
    have l1299 := L8 (0) (s 4 + q) (by clear * - hs1298; omega) (by clear * - hs1298; omega)
    have l1300 := L8 (0) (s 4 + q - 1) (by clear * - hs1298; omega) (by clear * - hs1298; omega)
    have A1301 := loc2t (s 8 + q)
    have w1302 := Wc (s 8) (s 8 + q) (by ring)
    have w1303 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m4 m5 m6 m7 j0 j1 j2 p1 p2 p3 p8 p0 g0 g1 g2 w1270 hs1271 l1294 hs1298 w1302 w1303 A1301; rcases A1301 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1304 := L1 (1) (s 3 + q) (by clear * - hs1271; omega) (by clear * - hs1271; omega)
    have l1305 := L1 (1) (s 3 + q - 1) (by clear * - hs1271; omega) (by clear * - hs1271; omega)
    have A1306 := loc2t (s 0 + q)
    have w1307 := Wc (s 0) (s 0 + q) (by ring)
    have w1308 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs1271 w1308 A1306; rcases A1306 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1309 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1310 := loc2t (s 3 + q)
  have w1311 := Wc (s 3) (s 3 + q) (by ring)
  have w1312 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1313 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ s 3 + q = (s 7 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j6 j8 p1 p2 p3 p4 p6 p8 p0 g0 g1 g2 g3 g4 g6 g8 w1311 w1312 A1310; rcases A1310 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1310
  rcases hs1313 with hs1313 | hs1313 | hs1313 | hs1313
  ·
    have l1314 := L5 (0) (s 3 + q) (by clear * - hs1313; omega) (by clear * - hs1313; omega)
    have l1315 := L5 (0) (s 3 + q - 1) (by clear * - hs1313; omega) (by clear * - hs1313; omega)
    have A1316 := loc2t (s 0 + q)
    have w1317 := Wc (s 0) (s 0 + q) (by ring)
    have w1318 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g1 g2 g3 g4 w1312 hs1313 l1315 w1318 A1316; rcases A1316 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1319 := L6 (0) (s 3 + q) (by clear * - hs1313; omega) (by clear * - hs1313; omega)
    have l1320 := L6 (0) (s 3 + q - 1) (by clear * - hs1313; omega) (by clear * - hs1313; omega)
    have A1321 := loc2t (s 7 + q)
    have w1322 := Wc (s 7) (s 7 + q) (by ring)
    have w1323 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
    have hs1324 : s 7 + q = (s 4 + 1 * K) := by clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j3 j4 j8 p1 p2 p3 p4 p7 p8 p0 g0 g1 g2 g3 g4 g8 w1311 w1312 hs1313 l1319 l1320 w1322 w1323 A1321; rcases A1321 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1321
    have l1325 := L4 (1) (s 7 + q) (by clear * - hs1324; omega) (by clear * - m4 hs1324; omega)
    have l1326 := L3 (1) (s 7 + q - 1) (by clear * - m3 hs1324; omega) (by clear * - hs1324; omega)
    have A1327 := loc2t (s 0 + q)
    have w1328 := Wc (s 0) (s 0 + q) (by ring)
    have w1329 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1330 : s 0 + q = (s 5 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j2 j5 j6 j8 k5 k6 p1 p2 p3 p5 p6 p8 p0 g1 g2 g8 w1312 hs1313 l1320 w1322 hs1324 l1325 w1328 w1329 A1327; rcases A1327 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1327
    have l1331 := L5 (0) (s 0 + q) (by clear * - hs1330; omega) (by clear * - m5 hs1330; omega)
    have l1332 := L4 (0) (s 0 + q - 1) (by clear * - m7 m8 hlast hs1324; omega) (by clear * - hs1330; omega)
    have A1333 := loc2t (s 1 + q)
    have w1334 := Wc (s 1) (s 1 + q) (by ring)
    have w1335 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1336 : s 1 + q = (s 6 + 0 * K) := by clear * - m0 m1 m2 m3 m7 m8 hlast j0 j1 j2 j5 j8 k5 p1 p2 p3 p5 p8 p0 g1 g2 g8 w1312 hs1313 l1320 w1322 hs1324 l1325 hs1330 w1334 w1335 A1333; rcases A1333 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1333
    have l1337 := L6 (0) (s 1 + q) (by clear * - hs1336; omega) (by clear * - hq1 m1 m2 m3 hs1324; omega)
    have l1338 := L5 (0) (s 1 + q - 1) (by clear * - m0 hs1330; omega) (by clear * - hs1336; omega)
    have A1339 := loc2t (s 2 + q)
    have w1340 := Wc (s 2) (s 2 + q) (by ring)
    have w1341 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1342 : ((s 6 + 0 * K) < s 2 + q ∧ s 2 + q < (s 7 + 0 * K)) := by clear * - hq1 m1 m2 m3 hs1324 hs1336; omega
    clear A1339
    have l1343 := L6 (0) (s 2 + q) (by clear * - hs1342; omega) (by clear * - hs1342; omega)
    have l1344 := L6 (0) (s 2 + q - 1) (by clear * - hs1342; omega) (by clear * - hs1342; omega)
    have A1345 := loc2t (s 4 + q)
    have w1346 := Wc (s 4) (s 4 + q) (by ring)
    have w1347 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m3 m5 m7 m8 hlast j0 j1 j2 j5 j6 j8 k5 k6 p1 p2 p3 p5 p6 p8 p0 g1 g2 g8 w1312 hs1313 l1320 w1322 hs1324 l1325 w1346 A1345; rcases A1345 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1348 := L7 (0) (s 3 + q) (by clear * - hs1313; omega) (by clear * - m7 hs1313; omega)
    have l1349 := L6 (0) (s 3 + q - 1) (by clear * - m6 hs1313; omega) (by clear * - hs1313; omega)
    have A1350 := loc2t (s 0 + q)
    have w1351 := Wc (s 0) (s 0 + q) (by ring)
    have w1352 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m7 m8 hlast j0 j1 j2 j4 j5 j6 j8 k5 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g2 g4 g8 w1311 w1312 hs1313 l1348 l1349 w1351 w1352 A1350; rcases A1350 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1353 := L1 (1) (s 3 + q) (by clear * - hs1313; omega) (by clear * - hs1313; omega)
    have l1354 := L1 (1) (s 3 + q - 1) (by clear * - hs1313; omega) (by clear * - hs1313; omega)
    have A1355 := loc2t (s 0 + q)
    have w1356 := Wc (s 0) (s 0 + q) (by ring)
    have w1357 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs1313 w1357 A1355; rcases A1355 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1358 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1359 := loc2t (s 0 + q)
  have w1360 := Wc (s 0) (s 0 + q) (by ring)
  have w1361 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1362 : ((s 0 + 0 * K) < s 0 + q ∧ s 0 + q < (s 1 + 0 * K)) ∨ s 0 + q = (s 1 + 0 * K) ∨ ((s 4 + 0 * K) < s 0 + q ∧ s 0 + q < (s 5 + 0 * K)) ∨ s 0 + q = (s 5 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ ((s 8 + 0 * K) < s 0 + q ∧ s 0 + q < (s 0 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j4 j5 j6 j7 j8 k5 k6 p1 p2 p4 p5 p6 p7 p8 p0 g0 g1 g2 g4 g7 g8 w1360 w1361 A1359; rcases A1359 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1359
  rcases hs1362 with hs1362 | hs1362 | hs1362 | hs1362 | hs1362 | hs1362
  ·
    have l1363 := L0 (0) (s 0 + q) (by clear * - hs1362; omega) (by clear * - hs1362; omega)
    have l1364 := L0 (0) (s 0 + q - 1) (by clear * - hs1362; omega) (by clear * - hs1362; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w1361 l1364; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1361 l1364; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1361 l1364; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1361 l1364; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1361 l1364; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1361 l1364; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1361 l1364; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1361 l1364; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1361 l1364; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T6
  ·
    have l1365 := L1 (0) (s 0 + q) (by clear * - hs1362; omega) (by clear * - m1 hs1362; omega)
    have l1366 := L0 (0) (s 0 + q - 1) (by clear * - hq1 hq2; omega) (by clear * - hs1362; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w1361 l1366; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1361 l1366; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1361 l1366; omega
    have e3 : v 3 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1360 w1361 l1365 l1366; omega
    have e4 : v 4 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1360 w1361 l1365 l1366; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1361 l1366; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1361 l1366; omega
    have e7 : v 7 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1360 w1361 l1365 l1366; omega
    have e8 : v 8 = 1 := by clear * - j0 j2 j3 j4 j5 j6 j7 j8 k2 k5 k6 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1360 w1361 l1365 l1366; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T6
  ·
    have l1367 := L4 (0) (s 0 + q) (by clear * - hs1362; omega) (by clear * - hs1362; omega)
    have l1368 := L4 (0) (s 0 + q - 1) (by clear * - hs1362; omega) (by clear * - hs1362; omega)
    have e0 : v 0 = -1 := by clear * - j0 g0 w1360 w1361 l1367 l1368; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 g1 w1360 w1361 l1367 l1368; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 g2 w1360 w1361 l1367 l1368; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k2 p1 p2 p3 p4 g3 g4 w1360 w1361 l1367 l1368; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 k1 k2 p1 p2 p3 p4 g3 g4 w1360 w1361 l1367 l1368; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 g5 w1360 w1361 l1367 l1368; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 g6 w1360 w1361 l1367 l1368; omega
    have e7 : v 7 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w1360 w1361 l1367 l1368; omega
    have e8 : v 8 = 1 := by clear * - j0 j5 j6 j7 j8 k5 k6 p5 p6 p7 p8 p0 g7 g8 w1360 w1361 l1367 l1368; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T6
  ·
    have l1369 := L5 (0) (s 0 + q) (by clear * - hs1362; omega) (by clear * - m5 hs1362; omega)
    have l1370 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1362; omega) (by clear * - hs1362; omega)
    have A1371 := loc2u (s 0 - q)
    have w1372 := Wc (s 0 - q) (s 0) (by ring)
    have w1373 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1374 : ((s 8 - 1 * K) < s 0 - q ∧ s 0 - q < (s 0 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w1360 hs1362 l1369 w1373 A1371; rcases A1371 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1371
    have l1375 := L8 (-1) (s 0 - q) (by clear * - hs1374; omega) (by clear * - hs1374; omega)
    have l1376 := L8 (-1) (s 0 - q - 1) (by clear * - hs1374; omega) (by clear * - hs1374; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1372 l1375; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1372 l1375; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1372 l1375; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1372 l1375; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1372 l1375; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1372 l1375; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1372 l1375; omega
    have e7 : v 7 = 1 := by clear * - j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w1360 l1369 w1372 l1375; omega
    have e8 : v 8 = 1 := by clear * - j0 j6 j7 j8 k6 p6 p7 p8 p0 g7 g8 w1360 l1369 w1372 l1375; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T6
  ·
    have l1377 := L6 (0) (s 0 + q) (by clear * - hs1362; omega) (by clear * - m6 hs1362; omega)
    have l1378 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1362; omega) (by clear * - hs1362; omega)
    have A1379 := loc2t (s 1 + q)
    have w1380 := Wc (s 1) (s 1 + q) (by ring)
    have w1381 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1382 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j7 j8 p1 p7 p8 g1 g7 g8 w1360 hs1362 l1377 w1380 A1379; rcases A1379 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1379
    have l1383 := L6 (0) (s 1 + q) (by clear * - hs1382; omega) (by clear * - hs1382; omega)
    have l1384 := L6 (0) (s 1 + q - 1) (by clear * - hs1382; omega) (by clear * - hs1382; omega)
    have A1385 := loc2t (s 2 + q)
    have w1386 := Wc (s 2) (s 2 + q) (by ring)
    have w1387 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j1 j2 j7 j8 p1 p2 p7 p8 g1 g2 g7 g8 w1360 hs1362 l1377 hs1382 w1386 A1385; rcases A1385 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1388 := L8 (0) (s 0 + q) (by clear * - hs1362; omega) (by clear * - hs1362; omega)
    have l1389 := L8 (0) (s 0 + q - 1) (by clear * - hs1362; omega) (by clear * - hs1362; omega)
    have e0 : v 0 = -1 := by clear * - j0 p0 g0 w1360 l1388; omega
    have e1 : v 1 = -1 := by clear * - j0 k1 p0 g1 w1360 l1388; omega
    have e2 : v 2 = -1 := by clear * - j0 k2 p0 g2 w1360 l1388; omega
    have e3 : v 3 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1360 l1388; omega
    have e4 : v 4 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1360 l1388; omega
    have e5 : v 5 = -1 := by clear * - j0 k5 p0 g5 w1360 l1388; omega
    have e6 : v 6 = -1 := by clear * - j0 k6 p0 g6 w1360 l1388; omega
    have e7 : v 7 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1360 l1388; omega
    have e8 : v 8 = 1 := by clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g3 g4 g7 g8 w1360 l1388; omega
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]; exact T6
theorem sub1390 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1391 := loc2t (s 3 + q)
  have w1392 := Wc (s 3) (s 3 + q) (by ring)
  have w1393 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1394 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 k5 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g7 g8 w1392 w1393 A1391; rcases A1391 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1391
  rcases hs1394 with hs1394 | hs1394
  ·
    have l1395 := L5 (0) (s 3 + q) (by clear * - hs1394; omega) (by clear * - hs1394; omega)
    have l1396 := L5 (0) (s 3 + q - 1) (by clear * - hs1394; omega) (by clear * - hs1394; omega)
    have A1397 := loc2t (s 0 + q)
    have w1398 := Wc (s 0) (s 0 + q) (by ring)
    have w1399 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g1 g2 g3 g4 w1393 hs1394 l1396 w1399 A1397; rcases A1397 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1400 := L1 (1) (s 3 + q) (by clear * - hs1394; omega) (by clear * - hs1394; omega)
    have l1401 := L1 (1) (s 3 + q - 1) (by clear * - hs1394; omega) (by clear * - hs1394; omega)
    have A1402 := loc2t (s 0 + q)
    have w1403 := Wc (s 0) (s 0 + q) (by ring)
    have w1404 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs1394 w1404 A1402; rcases A1402 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1405 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1406 := loc2t (s 3 + q)
  have w1407 := Wc (s 3) (s 3 + q) (by ring)
  have w1408 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1409 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j7 p1 p2 p3 p4 p7 p0 g0 g1 g2 g3 g4 g7 w1407 w1408 A1406; rcases A1406 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1406
  rcases hs1409 with hs1409 | hs1409 | hs1409 | hs1409 | hs1409 | hs1409
  ·
    have l1410 := L5 (0) (s 3 + q) (by clear * - hs1409; omega) (by clear * - hs1409; omega)
    have l1411 := L5 (0) (s 3 + q - 1) (by clear * - hs1409; omega) (by clear * - hs1409; omega)
    have A1412 := loc2t (s 0 + q)
    have w1413 := Wc (s 0) (s 0 + q) (by ring)
    have w1414 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g1 g2 g3 g4 w1408 hs1409 l1411 w1414 A1412; rcases A1412 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1415 := L6 (0) (s 3 + q) (by clear * - hs1409; omega) (by clear * - m6 hs1409; omega)
    have l1416 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs1409; omega) (by clear * - hs1409; omega)
    have A1417 := loc2t (s 0 + q)
    have w1418 := Wc (s 0) (s 0 + q) (by ring)
    have w1419 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g1 g2 g3 g4 w1408 hs1409 l1416 w1419 A1417; rcases A1417 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1420 := L6 (0) (s 3 + q) (by clear * - hs1409; omega) (by clear * - hs1409; omega)
    have l1421 := L6 (0) (s 3 + q - 1) (by clear * - hs1409; omega) (by clear * - hs1409; omega)
    have A1422 := loc2t (s 0 + q)
    have w1423 := Wc (s 0) (s 0 + q) (by ring)
    have w1424 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 k5 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g6 w1408 hs1409 l1421 w1424 A1422; rcases A1422 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1425 := L7 (0) (s 3 + q) (by clear * - hs1409; omega) (by clear * - hs1409; omega)
    have l1426 := L7 (0) (s 3 + q - 1) (by clear * - hs1409; omega) (by clear * - hs1409; omega)
    have A1427 := loc2t (s 0 + q)
    have w1428 := Wc (s 0) (s 0 + q) (by ring)
    have w1429 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1430 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k5 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g6 w1408 hs1409 l1426 w1428 w1429 A1427; rcases A1427 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1427
    have l1431 := L5 (0) (s 0 + q) (by clear * - hs1430; omega) (by clear * - m5 hs1430; omega)
    have l1432 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1430; omega) (by clear * - hs1430; omega)
    have A1433 := loc2t (s 2 + q)
    have w1434 := Wc (s 2) (s 2 + q) (by ring)
    have w1435 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1436 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m8 hlast j1 j2 j6 p1 p2 p6 g1 g2 g6 hs1409 w1428 hs1430 l1431 w1434 w1435 A1433; rcases A1433 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1433
    have l1437 := L7 (0) (s 2 + q) (by clear * - hs1436; omega) (by clear * - hs1436; omega)
    have l1438 := L7 (0) (s 2 + q - 1) (by clear * - hs1436; omega) (by clear * - hs1436; omega)
    have A1439 := loc2t (s 4 + q)
    have w1440 := Wc (s 4) (s 4 + q) (by ring)
    have w1441 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1442 : s 4 + q = (s 8 + 0 * K) := by clear * - m3 m4 m5 m6 m8 hlast j0 j1 j2 j6 j7 k7 p1 p2 p3 p4 p6 p7 g1 g2 g6 w1407 w1408 hs1409 l1425 l1426 w1428 w1429 hs1430 l1431 l1432 w1440 w1441 A1439; rcases A1439 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1439
    have l1443 := L8 (0) (s 4 + q) (by clear * - hs1442; omega) (by clear * - hq1 m4 hs1430; omega)
    have l1444 := L7 (0) (s 4 + q - 1) (by clear * - m2 m3 hs1436; omega) (by clear * - hs1442; omega)
    have A1445 := loc2t (s 5 + q)
    have w1446 := Wc (s 5) (s 5 + q) (by ring)
    have w1447 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m1 m2 m4 m5 m6 j0 j1 j2 j6 j7 k7 p1 p2 p3 p6 p7 p0 g1 g2 g6 w1408 hs1409 l1426 hs1430 hs1442 w1446 A1445; rcases A1445 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1448 := L8 (0) (s 3 + q) (by clear * - hs1409; omega) (by clear * - m8 hlast hs1409; omega)
    have l1449 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1409; omega) (by clear * - hs1409; omega)
    have A1450 := loc2t (s 0 + q)
    have w1451 := Wc (s 0) (s 0 + q) (by ring)
    have w1452 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1453 : s 0 + q = (s 5 + 0 * K) := by clear * - hA m0 m1 m2 m3 m4 m8 hlast j0 j1 j2 j4 j5 j6 j7 k5 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g6 w1407 w1408 hs1409 l1448 l1449 w1451 w1452 A1450; rcases A1450 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1450
    have l1454 := L5 (0) (s 0 + q) (by clear * - hs1453; omega) (by clear * - m5 hs1453; omega)
    have l1455 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1453; omega) (by clear * - hs1453; omega)
    have A1456 := loc2t (s 1 + q)
    have w1457 := Wc (s 1) (s 1 + q) (by ring)
    have w1458 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m8 hlast j0 j1 j2 j4 j5 j6 k5 p1 p2 p3 p4 p5 p6 p0 g1 g2 g4 g6 w1407 w1408 hs1409 l1448 l1449 hs1453 w1457 w1458 A1456; rcases A1456 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1459 := L1 (1) (s 3 + q) (by clear * - hs1409; omega) (by clear * - hs1409; omega)
    have l1460 := L1 (1) (s 3 + q - 1) (by clear * - hs1409; omega) (by clear * - hs1409; omega)
    have A1461 := loc2t (s 0 + q)
    have w1462 := Wc (s 0) (s 0 + q) (by ring)
    have w1463 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs1409 w1463 A1461; rcases A1461 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1464 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1465 := loc2t (s 3 + q)
  have w1466 := Wc (s 3) (s 3 + q) (by ring)
  have w1467 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1468 : ((s 5 + 0 * K) < s 3 + q ∧ s 3 + q < (s 6 + 0 * K)) ∨ s 3 + q = (s 6 + 0 * K) ∨ ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 k5 p1 p2 p3 p4 p5 p6 p8 p0 g0 g1 g2 g3 g4 g6 g8 w1466 w1467 A1465; rcases A1465 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1465
  rcases hs1468 with hs1468 | hs1468 | hs1468 | hs1468
  ·
    have l1469 := L5 (0) (s 3 + q) (by clear * - hs1468; omega) (by clear * - hs1468; omega)
    have l1470 := L5 (0) (s 3 + q - 1) (by clear * - hs1468; omega) (by clear * - hs1468; omega)
    have A1471 := loc2t (s 0 + q)
    have w1472 := Wc (s 0) (s 0 + q) (by ring)
    have w1473 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g1 g2 g3 g4 w1467 hs1468 l1470 w1473 A1471; rcases A1471 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1474 := L6 (0) (s 3 + q) (by clear * - hs1468; omega) (by clear * - m6 hs1468; omega)
    have l1475 := L5 (0) (s 3 + q - 1) (by clear * - m5 hs1468; omega) (by clear * - hs1468; omega)
    have A1476 := loc2t (s 0 + q)
    have w1477 := Wc (s 0) (s 0 + q) (by ring)
    have w1478 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 k5 p1 p2 p3 p4 p5 g1 g2 g3 g4 w1467 hs1468 l1475 w1478 A1476; rcases A1476 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1479 := L6 (0) (s 3 + q) (by clear * - hs1468; omega) (by clear * - hs1468; omega)
    have l1480 := L6 (0) (s 3 + q - 1) (by clear * - hs1468; omega) (by clear * - hs1468; omega)
    have A1481 := loc2t (s 0 + q)
    have w1482 := Wc (s 0) (s 0 + q) (by ring)
    have w1483 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 k5 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g6 w1467 hs1468 l1480 w1483 A1481; rcases A1481 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1484 := L1 (1) (s 3 + q) (by clear * - hs1468; omega) (by clear * - hs1468; omega)
    have l1485 := L1 (1) (s 3 + q - 1) (by clear * - hs1468; omega) (by clear * - hs1468; omega)
    have A1486 := loc2t (s 0 + q)
    have w1487 := Wc (s 0) (s 0 + q) (by ring)
    have w1488 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs1468 w1488 A1486; rcases A1486 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1489 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : v 5 ≤ -1)
    (g6 : 1 ≤ v 6)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1490 := loc2t (s 0 + q)
  have w1491 := Wc (s 0) (s 0 + q) (by ring)
  have w1492 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1493 : s 0 + q = (s 5 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k5 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g6 g7 g8 w1491 w1492 A1490; rcases A1490 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1490
  have l1494 := L5 (0) (s 0 + q) (by clear * - hs1493; omega) (by clear * - m5 hs1493; omega)
  have l1495 := L4 (0) (s 0 + q - 1) (by clear * - m4 hs1493; omega) (by clear * - hs1493; omega)
  have A1496 := loc2t (s 1 + q)
  have w1497 := Wc (s 1) (s 1 + q) (by ring)
  have w1498 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1499 : ((s 5 + 0 * K) < s 1 + q ∧ s 1 + q < (s 6 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 j1 j6 j7 j8 p1 p6 p7 p8 g1 g6 g7 g8 w1491 hs1493 l1494 w1497 A1496; rcases A1496 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1496
  have l1500 := L5 (0) (s 1 + q) (by clear * - hs1499; omega) (by clear * - hs1499; omega)
  have l1501 := L5 (0) (s 1 + q - 1) (by clear * - hs1499; omega) (by clear * - hs1499; omega)
  have A1502 := loc2t (s 2 + q)
  have w1503 := Wc (s 2) (s 2 + q) (by ring)
  have w1504 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 j1 j2 j6 j7 j8 p1 p2 p6 p7 p8 g1 g2 g6 g7 g8 w1491 hs1493 l1494 hs1499 w1503 A1502; rcases A1502 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1505 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1506 := loc2t (s 3 + q)
  have w1507 := Wc (s 3) (s 3 + q) (by ring)
  have w1508 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1509 : ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 j8 p1 p2 p3 p4 p5 p7 p8 p0 g0 g1 g2 g3 g4 g5 g7 g8 w1507 w1508 A1506; rcases A1506 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1506
  have l1510 := L1 (1) (s 3 + q) (by clear * - hs1509; omega) (by clear * - hs1509; omega)
  have l1511 := L1 (1) (s 3 + q - 1) (by clear * - hs1509; omega) (by clear * - hs1509; omega)
  have A1512 := loc2t (s 0 + q)
  have w1513 := Wc (s 0) (s 0 + q) (by ring)
  have w1514 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs1509 w1514 A1512; rcases A1512 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1515 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : v 7 ≤ -1)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1516 := loc2t (s 3 + q)
  have w1517 := Wc (s 3) (s 3 + q) (by ring)
  have w1518 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1519 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ ((s 7 + 0 * K) < s 3 + q ∧ s 3 + q < (s 8 + 0 * K)) ∨ s 3 + q = (s 8 + 0 * K) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j7 p1 p2 p3 p4 p5 p7 p0 g0 g1 g2 g3 g4 g5 g7 w1517 w1518 A1516; rcases A1516 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1516
  rcases hs1519 with hs1519 | hs1519 | hs1519 | hs1519
  ·
    have l1520 := L6 (0) (s 3 + q) (by clear * - hs1519; omega) (by clear * - hs1519; omega)
    have l1521 := L6 (0) (s 3 + q - 1) (by clear * - hs1519; omega) (by clear * - hs1519; omega)
    have A1522 := loc2t (s 0 + q)
    have w1523 := Wc (s 0) (s 0 + q) (by ring)
    have w1524 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 w1518 hs1519 l1521 w1524 A1522; rcases A1522 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1525 := L7 (0) (s 3 + q) (by clear * - hs1519; omega) (by clear * - hs1519; omega)
    have l1526 := L7 (0) (s 3 + q - 1) (by clear * - hs1519; omega) (by clear * - hs1519; omega)
    have A1527 := loc2t (s 0 + q)
    have w1528 := Wc (s 0) (s 0 + q) (by ring)
    have w1529 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    have hs1530 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k6 k7 p1 p2 p3 p4 p5 p6 p7 g1 g2 g3 g4 g5 w1518 hs1519 l1526 w1528 w1529 A1527; rcases A1527 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1527
    have l1531 := L6 (0) (s 0 + q) (by clear * - hs1530; omega) (by clear * - m6 hs1530; omega)
    have l1532 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1530; omega) (by clear * - hs1530; omega)
    have A1533 := loc2t (s 4 + q)
    have w1534 := Wc (s 4) (s 4 + q) (by ring)
    have w1535 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1536 : s 4 + q = (s 8 + 0 * K) := by clear * - hq1 m0 m2 m3 m4 m5 m6 j0 j1 j2 j3 j4 j5 j6 j7 k6 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g3 g4 g5 w1517 w1518 hs1519 l1525 l1526 hs1530 w1534 w1535 A1533; rcases A1533 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1533
    have l1537 := L8 (0) (s 4 + q) (by clear * - hs1536; omega) (by clear * - hq1 m4 m5 hs1530; omega)
    have l1538 := L7 (0) (s 4 + q - 1) (by clear * - m3 hs1519; omega) (by clear * - hs1536; omega)
    have A1539 := loc2t (s 1 + q)
    have w1540 := Wc (s 1) (s 1 + q) (by ring)
    have w1541 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1542 : s 1 + q = (s 7 + 0 * K) := by clear * - m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j5 j6 k6 p1 p2 p3 p5 p6 p0 g1 g2 g5 w1518 hs1519 l1526 hs1530 w1534 l1537 w1540 w1541 A1539; rcases A1539 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
    clear A1539
    have l1543 := L7 (0) (s 1 + q) (by clear * - hs1542; omega) (by clear * - m1 m2 hs1519; omega)
    have l1544 := L6 (0) (s 1 + q - 1) (by clear * - m0 hs1530; omega) (by clear * - hs1542; omega)
    have A1545 := loc2t (s 2 + q)
    have w1546 := Wc (s 2) (s 2 + q) (by ring)
    have w1547 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1548 : ((s 7 + 0 * K) < s 2 + q ∧ s 2 + q < (s 8 + 0 * K)) := by clear * - m1 m2 hs1519 hs1542; omega
    clear A1545
    have l1549 := L7 (0) (s 2 + q) (by clear * - hs1548; omega) (by clear * - hs1548; omega)
    have l1550 := L7 (0) (s 2 + q - 1) (by clear * - hs1548; omega) (by clear * - hs1548; omega)
    have A1551 := loc2t (s 5 + q)
    have w1552 := Wc (s 5) (s 5 + q) (by ring)
    have w1553 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1554 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 0 + 1 * K)) := by clear * - hq1 m4 m5 hs1530 hs1536; omega
    clear A1551
    have l1555 := L8 (0) (s 5 + q) (by clear * - hs1554; omega) (by clear * - hs1554; omega)
    have l1556 := L8 (0) (s 5 + q - 1) (by clear * - hs1554; omega) (by clear * - hs1554; omega)
    have A1557 := loc2t (s 6 + q)
    have w1558 := Wc (s 6) (s 6 + q) (by ring)
    have w1559 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    exfalso; (clear * - hq1 m3 m5 m6 j0 j1 j2 j5 j6 j7 k6 k7 p1 p2 p3 p5 p6 p7 p0 g1 g2 g5 w1518 hs1519 l1526 hs1530 w1534 l1537 hs1554 w1558 w1559 A1557; rcases A1557 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1560 := L8 (0) (s 3 + q) (by clear * - hs1519; omega) (by clear * - m8 hlast hs1519; omega)
    have l1561 := L7 (0) (s 3 + q - 1) (by clear * - m7 hs1519; omega) (by clear * - hs1519; omega)
    have A1562 := loc2t (s 0 + q)
    have w1563 := Wc (s 0) (s 0 + q) (by ring)
    have w1564 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hA m0 m1 m2 m3 m4 m5 m8 hlast j0 j1 j2 j4 j5 j6 j7 k6 k7 p1 p2 p3 p4 p5 p6 p7 p0 g1 g2 g4 g5 w1517 w1518 hs1519 l1560 l1561 w1563 w1564 A1562; rcases A1562 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1565 := L1 (1) (s 3 + q) (by clear * - hs1519; omega) (by clear * - hs1519; omega)
    have l1566 := L1 (1) (s 3 + q - 1) (by clear * - hs1519; omega) (by clear * - hs1519; omega)
    have A1567 := loc2t (s 0 + q)
    have w1568 := Wc (s 0) (s 0 + q) (by ring)
    have w1569 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs1519 w1569 A1567; rcases A1567 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1570 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1571 := loc2t (s 3 + q)
  have w1572 := Wc (s 3) (s 3 + q) (by ring)
  have w1573 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
  have hs1574 : ((s 6 + 0 * K) < s 3 + q ∧ s 3 + q < (s 7 + 0 * K)) ∨ ((s 1 + 1 * K) < s 3 + q ∧ s 3 + q < (s 2 + 1 * K)) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 j8 k1 k6 p1 p2 p3 p4 p5 p6 p8 p0 g1 g2 g3 g4 g5 g8 w1572 w1573 A1571; rcases A1571 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1571
  rcases hs1574 with hs1574 | hs1574
  ·
    have l1575 := L6 (0) (s 3 + q) (by clear * - hs1574; omega) (by clear * - hs1574; omega)
    have l1576 := L6 (0) (s 3 + q - 1) (by clear * - hs1574; omega) (by clear * - hs1574; omega)
    have A1577 := loc2t (s 0 + q)
    have w1578 := Wc (s 0) (s 0 + q) (by ring)
    have w1579 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - m0 m1 m2 m3 m4 m5 m7 m8 hlast j0 j1 j2 j3 j4 j5 j6 k6 p1 p2 p3 p4 p5 p6 g1 g2 g3 g4 g5 w1573 hs1574 l1576 w1579 A1577; rcases A1577 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
  ·
    have l1580 := L1 (1) (s 3 + q) (by clear * - hs1574; omega) (by clear * - hs1574; omega)
    have l1581 := L1 (1) (s 3 + q - 1) (by clear * - hs1574; omega) (by clear * - hs1574; omega)
    have A1582 := loc2t (s 0 + q)
    have w1583 := Wc (s 0) (s 0 + q) (by ring)
    have w1584 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
    exfalso; (clear * - hq1 m0 m3 m4 m5 m6 m7 m8 hlast j0 j1 j2 p1 p2 g0 g1 g2 hs1574 w1584 A1582; rcases A1582 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)
theorem sub1585 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : v 1 ≤ -1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : 1 ≤ v 4)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : 1 ≤ v 8)
    : ∃ w ∈ j9Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] ~r w := by
  obtain ⟨hq1, hq2, hA, m0, m1, m2, m3, m4, m5, m6, m7, m8, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, n0, n1, n2, n3, n4, n5, n6, n7, n8, k1, k2, k3, k4, k5, k6, k7, k8, L0, L1, L2, L3, L4, L5, L6, L7, L8, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, loc2t, loc2u⟩ := c
  have A1586 := loc2t (s 0 + q)
  have w1587 := Wc (s 0) (s 0 + q) (by ring)
  have w1588 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1589 : s 0 + q = (s 6 + 0 * K) := by clear * - hq1 hA m0 m1 m2 m3 m4 m5 j0 j1 j2 j3 j4 j5 j6 j7 j8 k1 k2 k6 p1 p2 p3 p4 p5 p6 p7 p8 p0 g1 g3 g4 g5 g7 g8 w1587 w1588 A1586; rcases A1586 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1586
  have l1590 := L6 (0) (s 0 + q) (by clear * - hs1589; omega) (by clear * - m6 hs1589; omega)
  have l1591 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1589; omega) (by clear * - hs1589; omega)
  have A1592 := loc2t (s 1 + q)
  have w1593 := Wc (s 1) (s 1 + q) (by ring)
  have w1594 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
  have hs1595 : ((s 6 + 0 * K) < s 1 + q ∧ s 1 + q < (s 7 + 0 * K)) := by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 j1 j7 j8 p1 p7 p8 g1 g7 g8 w1587 hs1589 l1590 w1593 A1592; rcases A1592 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  clear A1592
  have l1596 := L6 (0) (s 1 + q) (by clear * - hs1595; omega) (by clear * - hs1595; omega)
  have l1597 := L6 (0) (s 1 + q - 1) (by clear * - hs1595; omega) (by clear * - hs1595; omega)
  have A1598 := loc2t (s 2 + q)
  have w1599 := Wc (s 2) (s 2 + q) (by ring)
  have w1600 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
  exfalso; (clear * - hq1 m1 m2 m3 m4 m5 j1 j2 j7 j8 p1 p2 p7 p8 g1 g2 g7 g8 w1587 hs1589 l1590 hs1595 w1599 A1598; rcases A1598 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega)

end J9CycleWords
