import Collatz.Community.Ledger.EPeakDcThresholdsExt258

/- [lean-e] dc sign thresholds m=2152..2159 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt258; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt269

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2152 : epeakE 5838 2152 < (1 + (8 / 3) * (2 / 3) ^ 2152) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5838) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5838) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5838 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2151) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2152) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2153) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2152) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2152 {s : ℕ} (hs : 5838 ≤ s) :
    epeakE s 2152 < (1 + (8 / 3) * (2 / 3) ^ 2152) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2152

theorem dc_neg_of_ge_m2152 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2152)) / 16 + G / (64 * 3 ^ 2152))
        + epeakE s 2152)
    (hs : 5838 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2152

theorem threshold_m2153 : epeakE 5840 2153 < (1 + (8 / 3) * (2 / 3) ^ 2153) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5840) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5840) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5840 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2152) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2153) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2154) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2153) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2153 {s : ℕ} (hs : 5840 ≤ s) :
    epeakE s 2153 < (1 + (8 / 3) * (2 / 3) ^ 2153) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2153

theorem dc_neg_of_ge_m2153 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2153)) / 16 + G / (64 * 3 ^ 2153))
        + epeakE s 2153)
    (hs : 5840 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2153

theorem threshold_m2154 : epeakE 5843 2154 < (1 + (8 / 3) * (2 / 3) ^ 2154) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5843) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5843) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5843 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2153) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2154) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2155) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2154) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2154 {s : ℕ} (hs : 5843 ≤ s) :
    epeakE s 2154 < (1 + (8 / 3) * (2 / 3) ^ 2154) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2154

theorem dc_neg_of_ge_m2154 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2154)) / 16 + G / (64 * 3 ^ 2154))
        + epeakE s 2154)
    (hs : 5843 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2154

theorem threshold_m2155 : epeakE 5846 2155 < (1 + (8 / 3) * (2 / 3) ^ 2155) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5846) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5846) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5846 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2154) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2155) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2156) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2155) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2155 {s : ℕ} (hs : 5846 ≤ s) :
    epeakE s 2155 < (1 + (8 / 3) * (2 / 3) ^ 2155) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2155

theorem dc_neg_of_ge_m2155 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2155)) / 16 + G / (64 * 3 ^ 2155))
        + epeakE s 2155)
    (hs : 5846 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2155

theorem threshold_m2156 : epeakE 5849 2156 < (1 + (8 / 3) * (2 / 3) ^ 2156) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5849) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5849) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5849 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2155) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2156) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2157) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2156) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2156 {s : ℕ} (hs : 5849 ≤ s) :
    epeakE s 2156 < (1 + (8 / 3) * (2 / 3) ^ 2156) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2156

theorem dc_neg_of_ge_m2156 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2156)) / 16 + G / (64 * 3 ^ 2156))
        + epeakE s 2156)
    (hs : 5849 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2156

theorem threshold_m2157 : epeakE 5851 2157 < (1 + (8 / 3) * (2 / 3) ^ 2157) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5851) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5851) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5851 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2156) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2157) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2158) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2157) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2157 {s : ℕ} (hs : 5851 ≤ s) :
    epeakE s 2157 < (1 + (8 / 3) * (2 / 3) ^ 2157) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2157

theorem dc_neg_of_ge_m2157 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2157)) / 16 + G / (64 * 3 ^ 2157))
        + epeakE s 2157)
    (hs : 5851 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2157

theorem threshold_m2158 : epeakE 5854 2158 < (1 + (8 / 3) * (2 / 3) ^ 2158) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5854) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5854) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5854 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2157) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2158) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2159) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2158) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2158 {s : ℕ} (hs : 5854 ≤ s) :
    epeakE s 2158 < (1 + (8 / 3) * (2 / 3) ^ 2158) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2158

theorem dc_neg_of_ge_m2158 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2158)) / 16 + G / (64 * 3 ^ 2158))
        + epeakE s 2158)
    (hs : 5854 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2158

theorem threshold_m2159 : epeakE 5857 2159 < (1 + (8 / 3) * (2 / 3) ^ 2159) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5857) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5857) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5857 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2158) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2159) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2160) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2159) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2159 {s : ℕ} (hs : 5857 ≤ s) :
    epeakE s 2159 < (1 + (8 / 3) * (2 / 3) ^ 2159) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2159

theorem dc_neg_of_ge_m2159 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2159)) / 16 + G / (64 * 3 ^ 2159))
        + epeakE s 2159)
    (hs : 5857 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2159

end CollatzConjecture.EPeakDcThresholdsExt269
