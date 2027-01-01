import Collatz.Community.Ledger.J10CycleWordsP19

/-!
# `J = 10` cycle words: generated case analysis, part 20

Machine-generated (from an exhaustive z3-guided search) case analysis for the sign patterns
-+-+-+-+-+ of the labels `(v 0, …, v 9)` with `v 0` minimal. Each lemma locates the points `s i ± q`
among the jumps and closes every branch with `omega` on an explicit set of hypotheses.
-/

namespace J10CycleWords

set_option maxHeartbeats 4000000

theorem sub1015039 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    (hs1015036 : s 4 - q = (s 0 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  have A1015040 := loc2u (s 0 - q)
  have w1015041 := Wc (s 0 - q) (s 0) (by ring)
  have w1015042 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
  have hs1015043 : s 0 - q = (s 6 - 1 * K) ∨ s 0 - q = (s 8 - 1 * K) := by have hR := rU_10_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015040 (by clear * - hq1 hs1014630; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1014628 l1015030 w1015042 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1015041 w1015042 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1015041 w1015042 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1015041 w1015042 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1015041 w1015042 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w1015041 w1015042 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1015042 hR; omega); (next => clear * - j9 p9 p0 g9 w1015042 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g9 w1015041 hR; omega)
  clear A1015040
  rcases hs1015043 with hs1015043 | hs1015043
  ·
    have l1015044 := L6 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m6 hs1015043; omega)
    have l1015045 := L5 (-1) (s 0 - q - 1) (by clear * - m5 hs1015043; omega) (by clear * - hs1015043; omega)
    exact sub1015046 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036 hs1015043
  ·
    have l1015918 := L8 (-1) (s 0 - q) (by clear * - hs1015043; omega) (by clear * - m8 hs1015043; omega)
    have l1015919 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1015043; omega) (by clear * - hs1015043; omega)
    have A1015920 := loc2t (s 4 + q)
    have w1015921 := Wc (s 4) (s 4 + q) (by ring)
    have w1015922 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1015923 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015920 (by clear * - hA m0 m1 m2 m3 hs1014630 hs1015043; omega) (by clear * - m4 m5 m6 m7 hs1015043; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j9 k2 p1 p2 p3 p4 p9 p0 g1 g3 g9 w1014628 l1015030 w1015921 w1015922 hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1014628 l1015030 w1015921 hR; omega)
    clear A1015920
    have l1015924 := L8 (0) (s 4 + q) (by clear * - hs1015923; omega) (by clear * - hs1015923; omega)
    have l1015925 := L8 (0) (s 4 + q - 1) (by clear * - hs1015923; omega) (by clear * - hs1015923; omega)
    have A1015926 := loc2t (s 8 + q)
    have w1015927 := Wc (s 8) (s 8 + q) (by ring)
    have w1015928 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1015929 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1015043; omega
    clear A1015926
    have l1015930 := L0 (1) (s 8 + q) (by clear * - hs1015043; omega) (by clear * - m0 hs1015043; omega)
    have l1015931 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1015929; omega) (by clear * - hs1015929; omega)
    have A1015932 := loc2u (s 2 - q)
    have w1015933 := Wc (s 2 - q) (s 2) (by ring)
    have w1015934 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1015935 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015932 (by clear * - m0 m1 hs1015043; omega) (by clear * - m2 m3 hs1014630; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j9 p9 g2 g9 w1015933 w1015934 hR; omega); (next => clear * - j3 j9 p3 p4 p9 g3 g9 w1015922 l1015925 w1015933 hR; omega)
    clear A1015932
    have l1015936 := L8 (-1) (s 2 - q) (by clear * - hs1015935; omega) (by clear * - hs1015935; omega)
    have l1015937 := L8 (-1) (s 2 - q - 1) (by clear * - hs1015935; omega) (by clear * - hs1015935; omega)
    have A1015938 := loc2u (s 1 - q)
    have w1015939 := Wc (s 1 - q) (s 1) (by ring)
    have w1015940 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
    have hs1015941 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) := by clear * - m0 m1 hs1015043 hs1015935; omega
    clear A1015938
    have l1015942 := L8 (-1) (s 1 - q) (by clear * - hs1015941; omega) (by clear * - hs1015941; omega)
    have l1015943 := L8 (-1) (s 1 - q - 1) (by clear * - hs1015941; omega) (by clear * - hs1015941; omega)
    have A1015944 := loc2t (s 5 + q)
    have w1015945 := Wc (s 5) (s 5 + q) (by ring)
    have w1015946 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1015947 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) ∨ s 5 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015944 (by clear * - m4 hs1015923; omega) (by clear * - m5 m6 m7 hs1015043; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p2 p5 p9 g1 g9 w1014628 l1015030 w1015934 l1015937 w1015946 hR; omega)
    clear A1015944
    rcases hs1015947 with hs1015947 | hs1015947
    ·
      have l1015948 := L8 (0) (s 5 + q) (by clear * - hs1015947; omega) (by clear * - hs1015947; omega)
      have l1015949 := L8 (0) (s 5 + q - 1) (by clear * - hs1015947; omega) (by clear * - hs1015947; omega)
      have A1015950 := loc2t (s 6 + q)
      have w1015951 := Wc (s 6) (s 6 + q) (by ring)
      have w1015952 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1015953 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015950 (by clear * - m4 m5 hs1015923; omega) (by clear * - m6 m7 hs1015929; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j6 j9 p6 p9 g6 g9 w1015945 l1015948 w1015951 hR; omega); (next => clear * - j6 j9 p6 p9 g6 g9 w1015945 l1015948 w1015951 hR; omega)
      clear A1015950
      have l1015954 := L8 (0) (s 6 + q) (by clear * - hs1015953; omega) (by clear * - hs1015953; omega)
      have l1015955 := L8 (0) (s 6 + q - 1) (by clear * - hs1015953; omega) (by clear * - hs1015953; omega)
      have A1015956 := loc2t (s 7 + q)
      have w1015957 := Wc (s 7) (s 7 + q) (by ring)
      have w1015958 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1015959 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ s 7 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015956 (by clear * - m4 m5 m6 hs1015923; omega) (by clear * - m7 hs1015043; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j6 j9 p6 p7 p9 g6 g9 w1015945 l1015948 w1015958 hR; omega)
      clear A1015956
      rcases hs1015959 with hs1015959 | hs1015959
      ·
        have l1015960 := L8 (0) (s 7 + q) (by clear * - hs1015959; omega) (by clear * - hs1015959; omega)
        have l1015961 := L8 (0) (s 7 + q - 1) (by clear * - hs1015959; omega) (by clear * - hs1015959; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p4 p9 p0 g1 g9 w1014629 l1015031 w1015041 l1015918 w1015922 l1015925 w1015934 l1015937; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015918 w1015934 l1015937; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w1015933 w1015934 l1015936 l1015937; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015922 l1015925 w1015933 l1015936; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1015921 w1015922 l1015924 l1015925; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015921 l1015924 w1015945 l1015948; omega
        have e6 : v 6 = -1 := by clear * - j6 p6 g6 w1015945 l1015948 w1015951 l1015954; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1015951 l1015954 w1015957 l1015960; omega
        have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1015957 l1015960; omega
        have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015922 l1015925; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1015962 := L9 (0) (s 7 + q) (by clear * - hs1015959; omega) (by clear * - m7 hs1015043; omega)
        have l1015963 := L8 (0) (s 7 + q - 1) (by clear * - m4 m5 m6 hs1015923; omega) (by clear * - hs1015959; omega)
        have A1015964 := loc2u (s 7 - q)
        have w1015965 := Wc (s 7 - q) (s 7) (by ring)
        have w1015966 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
        have hs1015967 : s 7 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 7 - q ∧ s 7 - q < (s 2 + 0 * K)) ∨ s 7 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 7 - q ∧ s 7 - q < (s 4 + 0 * K)) := by have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015964 (by clear * - m4 m5 m6 hs1014630; omega) (by clear * - m7 hs1015923; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p2 p7 g1 g7 w1015934 l1015937 w1015951 l1015954 w1015965 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j3 j7 p3 p4 p7 g3 g7 w1015922 l1015925 w1015951 l1015954 w1015965 hR; omega); (next => clear * - j3 j7 p3 p4 p7 g3 g7 w1015922 l1015925 w1015951 l1015954 w1015965 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A1015964
        rcases hs1015967 with hs1015967 | hs1015967 | hs1015967 | hs1015967
        ·
          have l1015968 := L1 (0) (s 7 - q) (by clear * - hs1015967; omega) (by clear * - m1 hs1015967; omega)
          have l1015969 := L0 (0) (s 7 - q - 1) (by clear * - m4 m5 m6 hs1014630; omega) (by clear * - hs1015967; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p4 p9 p0 g1 g9 w1014629 l1015031 w1015041 l1015918 w1015922 l1015925 w1015934 l1015937; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015918 w1015934 l1015937; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1015933 w1015934 l1015936 l1015937; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015922 l1015925 w1015933 l1015936; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015921 w1015922 l1015924 l1015925; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015921 l1015924 w1015945 l1015948; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w1015945 l1015948 w1015951 l1015954; omega
          have e7 : v 7 = 1 := by clear * - j7 p2 p7 g7 w1015934 l1015937 w1015951 l1015954 w1015965 l1015968; omega
          have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015934 l1015937 w1015965 l1015968; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015922 l1015925; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1015970 := L1 (0) (s 7 - q) (by clear * - hs1015967; omega) (by clear * - hs1015967; omega)
          have l1015971 := L1 (0) (s 7 - q - 1) (by clear * - hs1015967; omega) (by clear * - hs1015967; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p4 p9 p0 g1 g9 w1014629 l1015031 w1015041 l1015918 w1015922 l1015925 w1015934 l1015937; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015918 w1015934 l1015937; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1015933 w1015934 l1015936 l1015937; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015922 l1015925 w1015933 l1015936; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015921 w1015922 l1015924 l1015925; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015921 l1015924 w1015945 l1015948; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w1015945 l1015948 w1015951 l1015954; omega
          have e7 : v 7 = 1 := by clear * - j7 p2 p7 g7 w1015934 l1015937 w1015951 l1015954 w1015965 l1015970; omega
          have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1015934 l1015937 w1015965 l1015970; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015922 l1015925; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1015972 := L3 (0) (s 7 - q) (by clear * - hs1015967; omega) (by clear * - m7 hs1015923; omega)
          have l1015973 := L2 (0) (s 7 - q - 1) (by clear * - m2 hs1015967; omega) (by clear * - hs1015967; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p4 p9 p0 g1 g9 w1014629 l1015031 w1015041 l1015918 w1015922 l1015925 w1015934 l1015937; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015918 w1015934 l1015937; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1015933 w1015934 l1015936 l1015937; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015922 l1015925 w1015933 l1015936; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015921 w1015922 l1015924 l1015925; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015921 l1015924 w1015945 l1015948; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w1015945 l1015948 w1015951 l1015954; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015922 l1015925 w1015951 l1015954 w1015965 l1015972; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015922 l1015925 w1015965 l1015972; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015922 l1015925; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1015974 := L3 (0) (s 7 - q) (by clear * - hs1015967; omega) (by clear * - hs1015967; omega)
          have l1015975 := L3 (0) (s 7 - q - 1) (by clear * - hs1015967; omega) (by clear * - hs1015967; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p4 p9 p0 g1 g9 w1014629 l1015031 w1015041 l1015918 w1015922 l1015925 w1015934 l1015937; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015041 l1015918 w1015934 l1015937; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1015933 w1015934 l1015936 l1015937; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1015922 l1015925 w1015933 l1015936; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1015921 w1015922 l1015924 l1015925; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1015921 l1015924 w1015945 l1015948; omega
          have e6 : v 6 = -1 := by clear * - j6 p6 g6 w1015945 l1015948 w1015951 l1015954; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1015922 l1015925 w1015951 l1015954 w1015965 l1015974; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1015922 l1015925 w1015965 l1015974; omega
          have e9 : v 9 = 1 := by clear * - j9 p4 p9 p0 g9 w1014629 l1015031 w1015922 l1015925; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1015976 := L9 (0) (s 5 + q) (by clear * - hs1015947; omega) (by clear * - m5 m6 m7 hs1015043; omega)
      have l1015977 := L8 (0) (s 5 + q - 1) (by clear * - m4 hs1015923; omega) (by clear * - hs1015947; omega)
      have A1015978 := loc2t (s 6 + q)
      have w1015979 := Wc (s 6) (s 6 + q) (by ring)
      have w1015980 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
      have hs1015981 : ((s 9 + 0 * K) < s 6 + q ∧ s 6 + q < (s 0 + 1 * K)) := by clear * - m5 m6 m7 hs1015043 hs1015947; omega
      clear A1015978
      have l1015982 := L9 (0) (s 6 + q) (by clear * - hs1015981; omega) (by clear * - hs1015981; omega)
      have l1015983 := L9 (0) (s 6 + q - 1) (by clear * - hs1015981; omega) (by clear * - hs1015981; omega)
      have A1015984 := loc2t (s 7 + q)
      have w1015985 := Wc (s 7) (s 7 + q) (by ring)
      have w1015986 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1015987 : ((s 9 + 0 * K) < s 7 + q ∧ s 7 + q < (s 0 + 1 * K)) := by clear * - m6 m7 hs1015043 hs1015981; omega
      clear A1015984
      have l1015988 := L9 (0) (s 7 + q) (by clear * - hs1015987; omega) (by clear * - hs1015987; omega)
      have l1015989 := L9 (0) (s 7 + q - 1) (by clear * - hs1015987; omega) (by clear * - hs1015987; omega)
      have A1015990 := loc2u (s 5 - q)
      have w1015991 := Wc (s 5 - q) (s 5) (by ring)
      have w1015992 := Wc (s 5 - q - 1) (s 5 - 1) (by ring)
      exfalso; (have hR := rU_22_28 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015990 (by clear * - m4 hs1014630; omega) (by clear * - m5 m6 m7 hs1015923; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j5 p1 p2 p5 g1 g5 w1015921 l1015924 w1015934 l1015937 w1015991 hR; omega); (next => clear * - j6 j9 p2 p6 p9 g6 g9 w1015934 l1015937 w1015979 l1015982 w1015991 hR; omega); (next => clear * - j6 j9 p2 p6 p9 g6 g9 w1015934 l1015937 w1015979 l1015982 w1015991 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w1015921 l1015924 w1015934 l1015937 w1015991 hR; omega); (next => clear * - j2 j5 p5 g2 g5 w1015921 l1015924 w1015934 l1015937 w1015991 hR; omega); (next => clear * - j6 j9 p4 p6 p9 g6 g9 w1015922 l1015925 w1015979 l1015982 w1015991 hR; omega); (next => clear * - j6 j9 p4 p6 p9 g6 g9 w1015922 l1015925 w1015979 l1015982 w1015991 hR; omega))

theorem sub1015032 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    (hs1014630 : s 0 + q = (s 4 + 0 * K))
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
  have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
  have A1015033 := loc2u (s 4 - q)
  have w1015034 := Wc (s 4 - q) (s 4) (by ring)
  have w1015035 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
  have hs1015036 : s 4 - q = (s 0 + 0 * K) := by clear * - hs1014630; omega
  clear A1015033
  have l1015037 := L0 (0) (s 4 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
  have l1015038 := L9 (-1) (s 4 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
  exact sub1015039 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630 hs1015036

theorem sub1014626 (K q : ℤ) (s v : ℕ → ℤ) (H : ℤ → ℤ) (c : Ctx K q s v H)
    (g0 : v 0 ≤ -1)
    (g1 : 1 ≤ v 1)
    (g2 : v 2 ≤ -1)
    (g3 : 1 ≤ v 3)
    (g4 : v 4 ≤ -1)
    (g5 : 1 ≤ v 5)
    (g6 : v 6 ≤ -1)
    (g7 : 1 ≤ v 7)
    (g8 : v 8 ≤ -1)
    (g9 : 1 ≤ v 9)
    : ∃ w ∈ j10Words, [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] ~r w := by
  obtain ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ := c
  have A1014627 := loc2t (s 0 + q)
  have w1014628 := Wc (s 0) (s 0 + q) (by ring)
  have w1014629 := Wc (s 0 - 1) (s 0 + q - 1) (by ring)
  have hs1014630 : s 0 + q = (s 2 + 0 * K) ∨ s 0 + q = (s 4 + 0 * K) ∨ s 0 + q = (s 6 + 0 * K) ∨ s 0 + q = (s 8 + 0 * K) := by have hR := rT_2_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1014627 (by clear * - hq1 hq2; omega) (by clear * - hq1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g9 w1014629 hR; omega); (next => clear * - j1 p1 g1 w1014628 hR; omega); (next => clear * - j1 p1 g1 w1014628 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j3 j4 j5 j6 j7 j8 j9 k4 k6 k8 p3 p4 p5 p6 p7 p8 p9 p0 g3 g5 g7 g9 w1014628 w1014629 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014628 w1014629 hR; omega); (next => clear * - j0 j1 j2 j3 k2 p1 p2 p3 g1 g3 w1014628 w1014629 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j5 j6 j7 j8 j9 k6 k8 p5 p6 p7 p8 p9 p0 g5 g7 g9 w1014628 w1014629 hR; omega); (next => clear * - j0 j5 p5 g0 g5 w1014628 w1014629 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 k2 k4 p1 p2 p3 p4 p5 g1 g3 g5 w1014628 w1014629 hR; omega); (next => clear * - hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1014628 w1014629 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1014628 w1014629 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w1014628 w1014629 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1014629 hR; omega); (next => clear * - j9 p9 p0 g9 w1014629 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g9 w1014628 hR; omega)
  clear A1014627
  rcases hs1014630 with hs1014630 | hs1014630 | hs1014630 | hs1014630
  ·
    have l1014631 := L2 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m2 hs1014630; omega)
    have l1014632 := L1 (0) (s 0 + q - 1) (by clear * - m1 hs1014630; omega) (by clear * - hs1014630; omega)
    exact sub1014633 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630
  ·
    have l1015030 := L4 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m4 hs1014630; omega)
    have l1015031 := L3 (0) (s 0 + q - 1) (by clear * - m3 hs1014630; omega) (by clear * - hs1014630; omega)
    exact sub1015032 K q s v H ⟨hq1, hq2, hA, hB, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, hlast, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, k1, k2, k3, k4, k5, k6, k7, k8, k9, L0, L1, L2, L3, L4, L5, L6, L7, L8, L9, Wc, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, loc2t, loc2u⟩ g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 hs1014630
  ·
    have l1015993 := L6 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m6 hs1014630; omega)
    have l1015994 := L5 (0) (s 0 + q - 1) (by clear * - m5 hs1014630; omega) (by clear * - hs1014630; omega)
    have A1015995 := loc2u (s 0 - q)
    have w1015996 := Wc (s 0 - q) (s 0) (by ring)
    have w1015997 := Wc (s 0 - q - 1) (s 0 - 1) (by ring)
    have hs1015998 : s 0 - q = (s 8 - 1 * K) := by have hR := rU_14_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1015995 (by clear * - hq1 hs1014630; omega) (by clear * - hq1 hq2; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR; (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1014628 l1015993 w1015997 hR; omega); (next => clear * - j0 j7 p7 g0 g7 w1015996 w1015997 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 k2 k4 k6 p1 p2 p3 p4 p5 p6 p7 g1 g3 g5 g7 w1015996 w1015997 hR; omega); (next => clear * - hR; omega); (next => clear * - j9 p9 p0 g9 w1015997 hR; omega); (next => clear * - j9 p9 p0 g9 w1015997 hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 k2 k4 k6 k8 p1 p2 p3 p4 p5 p6 p7 p8 p9 p0 g1 g3 g5 g7 g9 w1015996 hR; omega)
    clear A1015995
    have l1015999 := L8 (-1) (s 0 - q) (by clear * - hs1015998; omega) (by clear * - m8 hs1015998; omega)
    have l1016000 := L7 (-1) (s 0 - q - 1) (by clear * - m7 hs1015998; omega) (by clear * - hs1015998; omega)
    have A1016001 := loc2t (s 6 + q)
    have w1016002 := Wc (s 6) (s 6 + q) (by ring)
    have w1016003 := Wc (s 6 - 1) (s 6 + q - 1) (by ring)
    have hs1016004 : ((s 8 + 0 * K) < s 6 + q ∧ s 6 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016001 (by clear * - hA m0 m1 m2 m3 m4 m5 hs1014630 hs1015998; omega) (by clear * - m6 m7 hs1015998; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j0 j1 j2 j3 j4 j5 j9 k2 k4 p1 p2 p3 p4 p5 p6 p9 p0 g1 g3 g5 g9 w1014628 l1015993 w1016002 w1016003 hR; omega); (next => clear * - j0 j7 j8 j9 k8 p7 p8 p9 p0 g7 g9 w1014628 l1015993 w1016002 hR; omega)
    clear A1016001
    have l1016005 := L8 (0) (s 6 + q) (by clear * - hs1016004; omega) (by clear * - hs1016004; omega)
    have l1016006 := L8 (0) (s 6 + q - 1) (by clear * - hs1016004; omega) (by clear * - hs1016004; omega)
    have A1016007 := loc2t (s 8 + q)
    have w1016008 := Wc (s 8) (s 8 + q) (by ring)
    have w1016009 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1016010 : s 8 + q = (s 0 + 1 * K) := by clear * - hs1015998; omega
    clear A1016007
    have l1016011 := L0 (1) (s 8 + q) (by clear * - hs1016010; omega) (by clear * - m0 hs1015998; omega)
    have l1016012 := L9 (0) (s 8 + q - 1) (by clear * - m9 hlast hs1015998; omega) (by clear * - hs1015998; omega)
    have A1016013 := loc2u (s 2 - q)
    have w1016014 := Wc (s 2 - q) (s 2) (by ring)
    have w1016015 := Wc (s 2 - q - 1) (s 2 - 1) (by ring)
    have hs1016016 : ((s 8 - 1 * K) < s 2 - q ∧ s 2 - q < (s 9 - 1 * K)) ∨ ((s 9 - 1 * K) < s 2 - q ∧ s 2 - q < (s 0 + 0 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016013 (by clear * - m0 m1 hs1015998; omega) (by clear * - m2 m3 m4 m5 hs1014630; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j2 j9 p9 g2 g9 w1016014 w1016015 hR; omega); (next => clear * - hR; omega)
    clear A1016013
    rcases hs1016016 with hs1016016 | hs1016016
    ·
      have l1016017 := L8 (-1) (s 2 - q) (by clear * - hs1016016; omega) (by clear * - hs1016016; omega)
      have l1016018 := L8 (-1) (s 2 - q - 1) (by clear * - hs1016016; omega) (by clear * - hs1016016; omega)
      have A1016019 := loc2u (s 1 - q)
      have w1016020 := Wc (s 1 - q) (s 1) (by ring)
      have w1016021 := Wc (s 1 - q - 1) (s 1 - 1) (by ring)
      have hs1016022 : ((s 8 - 1 * K) < s 1 - q ∧ s 1 - q < (s 9 - 1 * K)) := by clear * - m0 m1 hs1015998 hs1016016; omega
      clear A1016019
      have l1016023 := L8 (-1) (s 1 - q) (by clear * - hs1016022; omega) (by clear * - hs1016022; omega)
      have l1016024 := L8 (-1) (s 1 - q - 1) (by clear * - hs1016022; omega) (by clear * - hs1016022; omega)
      have A1016025 := loc2u (s 4 - q)
      have w1016026 := Wc (s 4 - q) (s 4) (by ring)
      have w1016027 := Wc (s 4 - q - 1) (s 4 - 1) (by ring)
      have hs1016028 : ((s 8 - 1 * K) < s 4 - q ∧ s 4 - q < (s 9 - 1 * K)) := by have hR := rU_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016025 (by clear * - m2 m3 hs1016016; omega) (by clear * - m4 m5 hs1014630; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j4 j9 p9 g4 g9 w1016026 w1016027 hR; omega); (next => clear * - j5 j9 p5 p6 p9 g5 g9 w1016003 l1016006 w1016026 hR; omega)
      clear A1016025
      have l1016029 := L8 (-1) (s 4 - q) (by clear * - hs1016028; omega) (by clear * - hs1016028; omega)
      have l1016030 := L8 (-1) (s 4 - q - 1) (by clear * - hs1016028; omega) (by clear * - hs1016028; omega)
      have A1016031 := loc2t (s 7 + q)
      have w1016032 := Wc (s 7) (s 7 + q) (by ring)
      have w1016033 := Wc (s 7 - 1) (s 7 + q - 1) (by ring)
      have hs1016034 : ((s 8 + 0 * K) < s 7 + q ∧ s 7 + q < (s 9 + 0 * K)) ∨ s 7 + q = (s 9 + 0 * K) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016031 (by clear * - m6 hs1016004; omega) (by clear * - m7 hs1016010; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j1 j9 p1 p2 p7 p9 g1 g9 w1014628 l1015993 w1016015 l1016018 w1016033 hR; omega)
      clear A1016031
      rcases hs1016034 with hs1016034 | hs1016034
      ·
        have l1016035 := L8 (0) (s 7 + q) (by clear * - hs1016034; omega) (by clear * - hs1016034; omega)
        have l1016036 := L8 (0) (s 7 + q - 1) (by clear * - hs1016034; omega) (by clear * - hs1016034; omega)
        have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p6 p9 p0 g1 g9 w1014629 l1015994 w1015996 l1015999 w1016003 l1016006 w1016015 l1016018; omega
        have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015996 l1015999 w1016015 l1016018; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w1016014 w1016015 l1016017 l1016018; omega
        have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1016014 l1016017 w1016027 l1016030; omega
        have e4 : v 4 = -1 := by clear * - j4 g4 w1016026 w1016027 l1016029 l1016030; omega
        have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1016003 l1016006 w1016026 l1016029; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1016002 w1016003 l1016005 l1016006; omega
        have e7 : v 7 = 1 := by clear * - j7 p7 g7 w1016002 l1016005 w1016032 l1016035; omega
        have e8 : v 8 = -1 := by clear * - j8 p8 g8 w1016032 l1016035; omega
        have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1014629 l1015994 w1016003 l1016006; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
      ·
        have l1016037 := L9 (0) (s 7 + q) (by clear * - hs1016034; omega) (by clear * - m7 hs1015998; omega)
        have l1016038 := L8 (0) (s 7 + q - 1) (by clear * - m6 hs1016004; omega) (by clear * - hs1016034; omega)
        have A1016039 := loc2u (s 3 - q)
        have w1016040 := Wc (s 3 - q) (s 3) (by ring)
        have w1016041 := Wc (s 3 - q - 1) (s 3 - 1) (by ring)
        have hs1016042 : ((s 8 - 1 * K) < s 3 - q ∧ s 3 - q < (s 9 - 1 * K)) := by clear * - m0 m1 m2 m3 hs1015998 hs1016028; omega
        clear A1016039
        have l1016043 := L8 (-1) (s 3 - q) (by clear * - hs1016042; omega) (by clear * - hs1016042; omega)
        have l1016044 := L8 (-1) (s 3 - q - 1) (by clear * - hs1016042; omega) (by clear * - hs1016042; omega)
        have A1016045 := loc2u (s 6 - q)
        have w1016046 := Wc (s 6 - q) (s 6) (by ring)
        have w1016047 := Wc (s 6 - q - 1) (s 6 - 1) (by ring)
        have hs1016048 : s 6 - q = (s 0 + 0 * K) := by clear * - hs1014630; omega
        clear A1016045
        have l1016049 := L0 (0) (s 6 - q) (by clear * - hs1014630; omega) (by clear * - m0 hs1014630; omega)
        have l1016050 := L9 (-1) (s 6 - q - 1) (by clear * - m9 hlast hs1014630; omega) (by clear * - hs1014630; omega)
        have A1016051 := loc2u (s 7 - q)
        have w1016052 := Wc (s 7 - q) (s 7) (by ring)
        have w1016053 := Wc (s 7 - q - 1) (s 7 - 1) (by ring)
        have hs1016054 : s 7 - q = (s 1 + 0 * K) ∨ ((s 1 + 0 * K) < s 7 - q ∧ s 7 - q < (s 2 + 0 * K)) ∨ s 7 - q = (s 3 + 0 * K) ∨ ((s 3 + 0 * K) < s 7 - q ∧ s 7 - q < (s 4 + 0 * K)) ∨ s 7 - q = (s 5 + 0 * K) ∨ ((s 5 + 0 * K) < s 7 - q ∧ s 7 - q < (s 6 + 0 * K)) := by have hR := rU_22_32 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016051 (by clear * - m6 hs1014630; omega) (by clear * - m7 hs1016004; omega); rcases hR with hR | hR | hR | hR | hR | hR | hR | hR | hR | hR | hR; (next => clear * - j1 j7 p1 p2 p7 g1 g7 w1016002 l1016005 w1016015 l1016018 w1016052 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j2 j7 p7 g2 g7 w1016002 l1016005 w1016015 l1016018 w1016052 hR; omega); (next => clear * - j2 j7 p7 g2 g7 w1016002 l1016005 w1016015 l1016018 w1016052 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega); (next => clear * - j4 j7 p7 g4 g7 w1016002 l1016005 w1016027 l1016030 w1016052 hR; omega); (next => clear * - j4 j7 p7 g4 g7 w1016002 l1016005 w1016027 l1016030 w1016052 hR; omega); (next => clear * - hR; omega); (next => clear * - hR; omega)
        clear A1016051
        rcases hs1016054 with hs1016054 | hs1016054 | hs1016054 | hs1016054 | hs1016054 | hs1016054
        ·
          have l1016055 := L1 (0) (s 7 - q) (by clear * - hs1016054; omega) (by clear * - m1 hs1016054; omega)
          have l1016056 := L0 (0) (s 7 - q - 1) (by clear * - m6 hs1014630; omega) (by clear * - hs1016054; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p6 p9 p0 g1 g9 w1014629 l1015994 w1015996 l1015999 w1016003 l1016006 w1016015 l1016018; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015996 l1015999 w1016015 l1016018; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1016014 w1016015 l1016017 l1016018; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1016014 l1016017 w1016027 l1016030; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1016026 w1016027 l1016029 l1016030; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1016003 l1016006 w1016026 l1016029; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1016002 w1016003 l1016005 l1016006; omega
          have e7 : v 7 = 1 := by clear * - j7 p2 p7 g7 w1016002 l1016005 w1016015 l1016018 w1016052 l1016055; omega
          have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1016015 l1016018 w1016052 l1016055; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1014629 l1015994 w1016003 l1016006; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1016057 := L1 (0) (s 7 - q) (by clear * - hs1016054; omega) (by clear * - hs1016054; omega)
          have l1016058 := L1 (0) (s 7 - q - 1) (by clear * - hs1016054; omega) (by clear * - hs1016054; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p6 p9 p0 g1 g9 w1014629 l1015994 w1015996 l1015999 w1016003 l1016006 w1016015 l1016018; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015996 l1015999 w1016015 l1016018; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1016014 w1016015 l1016017 l1016018; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1016014 l1016017 w1016027 l1016030; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1016026 w1016027 l1016029 l1016030; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1016003 l1016006 w1016026 l1016029; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1016002 w1016003 l1016005 l1016006; omega
          have e7 : v 7 = 1 := by clear * - j7 p2 p7 g7 w1016002 l1016005 w1016015 l1016018 w1016052 l1016057; omega
          have e8 : v 8 = -1 := by clear * - j8 p2 p8 g8 w1016015 l1016018 w1016052 l1016057; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1014629 l1015994 w1016003 l1016006; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1016059 := L3 (0) (s 7 - q) (by clear * - hs1016054; omega) (by clear * - m3 hs1016054; omega)
          have l1016060 := L2 (0) (s 7 - q - 1) (by clear * - m2 hs1016054; omega) (by clear * - hs1016054; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p6 p9 p0 g1 g9 w1014629 l1015994 w1015996 l1015999 w1016003 l1016006 w1016015 l1016018; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015996 l1015999 w1016015 l1016018; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1016014 w1016015 l1016017 l1016018; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1016014 l1016017 w1016027 l1016030; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1016026 w1016027 l1016029 l1016030; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1016003 l1016006 w1016026 l1016029; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1016002 w1016003 l1016005 l1016006; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1016002 l1016005 w1016027 l1016030 w1016052 l1016059; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1016027 l1016030 w1016052 l1016059; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1014629 l1015994 w1016003 l1016006; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1016061 := L3 (0) (s 7 - q) (by clear * - hs1016054; omega) (by clear * - hs1016054; omega)
          have l1016062 := L3 (0) (s 7 - q - 1) (by clear * - hs1016054; omega) (by clear * - hs1016054; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p6 p9 p0 g1 g9 w1014629 l1015994 w1015996 l1015999 w1016003 l1016006 w1016015 l1016018; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015996 l1015999 w1016015 l1016018; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1016014 w1016015 l1016017 l1016018; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1016014 l1016017 w1016027 l1016030; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1016026 w1016027 l1016029 l1016030; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1016003 l1016006 w1016026 l1016029; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1016002 w1016003 l1016005 l1016006; omega
          have e7 : v 7 = 1 := by clear * - j7 p4 p7 g7 w1016002 l1016005 w1016027 l1016030 w1016052 l1016061; omega
          have e8 : v 8 = -1 := by clear * - j8 p4 p8 g8 w1016027 l1016030 w1016052 l1016061; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1014629 l1015994 w1016003 l1016006; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1016063 := L5 (0) (s 7 - q) (by clear * - hs1016054; omega) (by clear * - m7 hs1016004; omega)
          have l1016064 := L4 (0) (s 7 - q - 1) (by clear * - m4 hs1016054; omega) (by clear * - hs1016054; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p6 p9 p0 g1 g9 w1014629 l1015994 w1015996 l1015999 w1016003 l1016006 w1016015 l1016018; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015996 l1015999 w1016015 l1016018; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1016014 w1016015 l1016017 l1016018; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1016014 l1016017 w1016027 l1016030; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1016026 w1016027 l1016029 l1016030; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1016003 l1016006 w1016026 l1016029; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1016002 w1016003 l1016005 l1016006; omega
          have e7 : v 7 = 1 := by clear * - j7 p6 p7 g7 w1016002 w1016003 l1016005 l1016006 w1016052 l1016063; omega
          have e8 : v 8 = -1 := by clear * - j8 p6 p8 g8 w1016003 l1016006 w1016052 l1016063; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1014629 l1015994 w1016003 l1016006; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
        ·
          have l1016065 := L5 (0) (s 7 - q) (by clear * - hs1016054; omega) (by clear * - hs1016054; omega)
          have l1016066 := L5 (0) (s 7 - q - 1) (by clear * - hs1016054; omega) (by clear * - hs1016054; omega)
          have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p2 p6 p9 p0 g1 g9 w1014629 l1015994 w1015996 l1015999 w1016003 l1016006 w1016015 l1016018; omega
          have e1 : v 1 = 1 := by clear * - j1 p1 p2 g1 w1015996 l1015999 w1016015 l1016018; omega
          have e2 : v 2 = -1 := by clear * - j2 g2 w1016014 w1016015 l1016017 l1016018; omega
          have e3 : v 3 = 1 := by clear * - j3 p3 p4 g3 w1016014 l1016017 w1016027 l1016030; omega
          have e4 : v 4 = -1 := by clear * - j4 g4 w1016026 w1016027 l1016029 l1016030; omega
          have e5 : v 5 = 1 := by clear * - j5 p5 p6 g5 w1016003 l1016006 w1016026 l1016029; omega
          have e6 : v 6 = -1 := by clear * - j6 g6 w1016002 w1016003 l1016005 l1016006; omega
          have e7 : v 7 = 1 := by clear * - j7 p6 p7 g7 w1016002 w1016003 l1016005 l1016006 w1016052 l1016065; omega
          have e8 : v 8 = -1 := by clear * - j8 p6 p8 g8 w1016003 l1016006 w1016052 l1016065; omega
          have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1014629 l1015994 w1016003 l1016006; omega
          rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11
    ·
      have l1016067 := L9 (-1) (s 2 - q) (by clear * - hs1016016; omega) (by clear * - hs1016016; omega)
      have l1016068 := L9 (-1) (s 2 - q - 1) (by clear * - hs1016016; omega) (by clear * - hs1016016; omega)
      rcases (show v 7 = 1 ∨ v 7 = 2 from by clear * - j7 p6 p7 g7 w1014629 l1015994 w1015997 l1016000 w1016002 w1016003 l1016005 l1016006; omega) with h1016069 | h1016069
      ·
        have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 j9 k4 p3 p4 p5 p6 p9 g3 g5 g9 w1014629 l1015994 w1015996 l1015999 w1016003 l1016006 w1016014 l1016067; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j9 k4 p1 p2 p3 p4 p5 p6 p9 g2 g3 g5 g9 w1014629 l1015994 w1015996 l1015999 w1016003 l1016006 w1016014 w1016015 l1016067 l1016068; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w1016014 w1016015 l1016067 l1016068; omega
        have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 p0 g3 g5 w1015996 l1015999 w1016003 l1016006 w1016014 l1016067; omega
        have e4 : v 4 = -2 := by clear * - j0 j3 j4 j5 j9 k4 p3 p4 p5 p6 p9 g3 g5 g9 w1014629 l1015994 w1015996 l1015999 w1016003 l1016006 w1016014 l1016067; omega
        have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 p0 g3 g5 w1015996 l1015999 w1016003 l1016006 w1016014 l1016067; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1016002 w1016003 l1016005 l1016006; omega
        have e7 : v 7 = 1 := by clear * - h1016069; omega
        have e8 : v 8 = -1 := by clear * - j0 j7 j8 k8 p6 p7 p8 g8 w1014628 w1014629 l1015993 l1015994 w1016003 l1016006 h1016069; omega
        have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1014629 l1015994 w1016003 l1016006; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T24
      ·
        have e0 : v 0 = -2 := by clear * - j0 j3 j4 j5 j7 k4 p3 p4 p5 p6 p7 p0 g3 g5 w1014628 w1014629 l1015993 l1015994 w1015997 l1016000 w1016002 w1016003 l1016005 l1016006 w1016014 l1016067 h1016069; omega
        have e1 : v 1 = 2 := by clear * - j0 j1 j2 j3 j4 j5 j7 k4 p1 p2 p3 p4 p5 p6 p7 p0 g2 g3 g5 w1014628 w1014629 l1015993 l1015994 w1015997 l1016000 w1016002 w1016003 l1016005 l1016006 w1016014 w1016015 l1016067 l1016068 h1016069; omega
        have e2 : v 2 = -1 := by clear * - j2 g2 w1016014 w1016015 l1016067 l1016068; omega
        have e3 : v 3 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 p0 g3 g5 w1015996 l1015999 w1016003 l1016006 w1016014 l1016067; omega
        have e4 : v 4 = -2 := by clear * - j0 j3 j4 j5 j7 k4 p3 p4 p5 p6 p7 p0 g3 g5 w1014628 w1014629 l1015993 l1015994 w1015997 l1016000 w1016002 w1016003 l1016005 l1016006 w1016014 l1016067 h1016069; omega
        have e5 : v 5 = 1 := by clear * - j0 j3 j4 j5 k4 p3 p4 p5 p6 p0 g3 g5 w1015996 l1015999 w1016003 l1016006 w1016014 l1016067; omega
        have e6 : v 6 = -1 := by clear * - j6 g6 w1016002 w1016003 l1016005 l1016006; omega
        have e7 : v 7 = 2 := by clear * - h1016069; omega
        have e8 : v 8 = -2 := by clear * - j0 j3 j4 j5 j7 j8 k4 p3 p4 p5 p6 p7 p8 p0 g3 g5 w1014628 l1015993 w1016002 w1016003 l1016005 l1016006 w1016014 l1016067 h1016069; omega
        have e9 : v 9 = 1 := by clear * - j9 p6 p9 p0 g9 w1014629 l1015994 w1016003 l1016006; omega
        rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T25
  ·
    have l1016070 := L8 (0) (s 0 + q) (by clear * - hs1014630; omega) (by clear * - m8 hs1014630; omega)
    have l1016071 := L7 (0) (s 0 + q - 1) (by clear * - m7 hs1014630; omega) (by clear * - hs1014630; omega)
    have A1016072 := loc2t (s 8 + q)
    have w1016073 := Wc (s 8) (s 8 + q) (by ring)
    have w1016074 := Wc (s 8 - 1) (s 8 + q - 1) (by ring)
    have hs1016075 : ((s 8 + 0 * K) < s 8 + q ∧ s 8 + q < (s 9 + 0 * K)) := by have hR := rT_18_20 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 hlast A1016072 (by clear * - hq1 hq2; omega) (by clear * - hq1 hs1014630; omega); rcases hR with hR | hR | hR; (next => clear * - hR; omega); (next => clear * - j9 p9 g9 w1016073 hR; omega); (next => clear * - j9 p9 g9 w1016073 hR; omega)
    clear A1016072
    have l1016076 := L8 (0) (s 8 + q) (by clear * - hs1016075; omega) (by clear * - hs1016075; omega)
    have l1016077 := L8 (0) (s 8 + q - 1) (by clear * - hs1016075; omega) (by clear * - hs1016075; omega)
    have A1016078 := loc2t (s 1 + q)
    have w1016079 := Wc (s 1) (s 1 + q) (by ring)
    have w1016080 := Wc (s 1 - 1) (s 1 + q - 1) (by ring)
    have hs1016081 : ((s 8 + 0 * K) < s 1 + q ∧ s 1 + q < (s 9 + 0 * K)) := by clear * - m0 m1 m2 m3 m4 m5 m6 m7 hs1014630 hs1016075; omega
    clear A1016078
    have l1016082 := L8 (0) (s 1 + q) (by clear * - hs1016081; omega) (by clear * - hs1016081; omega)
    have l1016083 := L8 (0) (s 1 + q - 1) (by clear * - hs1016081; omega) (by clear * - hs1016081; omega)
    have A1016084 := loc2t (s 2 + q)
    have w1016085 := Wc (s 2) (s 2 + q) (by ring)
    have w1016086 := Wc (s 2 - 1) (s 2 + q - 1) (by ring)
    have hs1016087 : ((s 8 + 0 * K) < s 2 + q ∧ s 2 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hs1016075 hs1016081; omega
    clear A1016084
    have l1016088 := L8 (0) (s 2 + q) (by clear * - hs1016087; omega) (by clear * - hs1016087; omega)
    have l1016089 := L8 (0) (s 2 + q - 1) (by clear * - hs1016087; omega) (by clear * - hs1016087; omega)
    have A1016090 := loc2t (s 3 + q)
    have w1016091 := Wc (s 3) (s 3 + q) (by ring)
    have w1016092 := Wc (s 3 - 1) (s 3 + q - 1) (by ring)
    have hs1016093 : ((s 8 + 0 * K) < s 3 + q ∧ s 3 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hs1016075 hs1016081; omega
    clear A1016090
    have l1016094 := L8 (0) (s 3 + q) (by clear * - hs1016093; omega) (by clear * - hs1016093; omega)
    have l1016095 := L8 (0) (s 3 + q - 1) (by clear * - hs1016093; omega) (by clear * - hs1016093; omega)
    have A1016096 := loc2t (s 4 + q)
    have w1016097 := Wc (s 4) (s 4 + q) (by ring)
    have w1016098 := Wc (s 4 - 1) (s 4 + q - 1) (by ring)
    have hs1016099 : ((s 8 + 0 * K) < s 4 + q ∧ s 4 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hs1016075 hs1016081; omega
    clear A1016096
    have l1016100 := L8 (0) (s 4 + q) (by clear * - hs1016099; omega) (by clear * - hs1016099; omega)
    have l1016101 := L8 (0) (s 4 + q - 1) (by clear * - hs1016099; omega) (by clear * - hs1016099; omega)
    have A1016102 := loc2t (s 5 + q)
    have w1016103 := Wc (s 5) (s 5 + q) (by ring)
    have w1016104 := Wc (s 5 - 1) (s 5 + q - 1) (by ring)
    have hs1016105 : ((s 8 + 0 * K) < s 5 + q ∧ s 5 + q < (s 9 + 0 * K)) := by clear * - m1 m2 m3 m4 m5 m6 m7 hs1016075 hs1016081; omega
    clear A1016102
    have l1016106 := L8 (0) (s 5 + q) (by clear * - hs1016105; omega) (by clear * - hs1016105; omega)
    have l1016107 := L8 (0) (s 5 + q - 1) (by clear * - hs1016105; omega) (by clear * - hs1016105; omega)
    rcases (show v 6 = -2 ∨ v 6 = -1 from by clear * - j0 k6 p8 g6 w1014628 w1014629 l1016070 l1016071 w1016074 l1016077; omega) with h1016108 | h1016108
    ·
      have e0 : v 0 = -2 := by clear * - j0 k6 p8 w1014628 w1014629 l1016070 l1016071 w1016074 l1016077 h1016108; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1016070 w1016079 l1016082; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1016079 l1016082 w1016085 l1016088; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1016085 l1016088 w1016091 l1016094; omega
      have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1016091 l1016094 w1016097 l1016100; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1016097 l1016100 w1016103 l1016106; omega
      have e6 : v 6 = -2 := by clear * - h1016108; omega
      have e7 : v 7 = 2 := by clear * - j0 j5 j6 j7 k6 p5 p6 p7 p8 g5 w1014628 w1014629 l1016070 l1016071 w1016074 l1016077 w1016097 l1016100 w1016103 l1016106 h1016108; omega
      have e8 : v 8 = -1 := by clear * - j8 g8 w1016074 l1016077; omega
      have e9 : v 9 = 1 := by clear * - j9 p8 p9 p0 g9 w1014629 l1016071 w1016074 l1016077; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T8
    ·
      have e0 : v 0 = -2 := by clear * - j0 j1 j9 p1 p8 p9 p0 g1 g9 w1014628 w1014629 l1016070 l1016071 w1016074 l1016077 w1016079 l1016082; omega
      have e1 : v 1 = 1 := by clear * - j1 p1 g1 w1014628 l1016070 w1016079 l1016082; omega
      have e2 : v 2 = -1 := by clear * - j2 p2 g2 w1016079 l1016082 w1016085 l1016088; omega
      have e3 : v 3 = 1 := by clear * - j3 p3 g3 w1016085 l1016088 w1016091 l1016094; omega
      have e4 : v 4 = -1 := by clear * - j4 p4 g4 w1016091 l1016094 w1016097 l1016100; omega
      have e5 : v 5 = 1 := by clear * - j5 p5 g5 w1016097 l1016100 w1016103 l1016106; omega
      have e6 : v 6 = -1 := by clear * - h1016108; omega
      have e7 : v 7 = 1 := by clear * - j5 j6 j7 p5 p6 p7 p8 g5 g7 w1016074 l1016077 w1016097 l1016100 h1016108; omega
      have e8 : v 8 = -1 := by clear * - j8 g8 w1016074 l1016077; omega
      have e9 : v 9 = 1 := by clear * - j9 p8 p9 p0 g9 w1014629 l1016071 w1016074 l1016077; omega
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]; exact T11

end J10CycleWords
