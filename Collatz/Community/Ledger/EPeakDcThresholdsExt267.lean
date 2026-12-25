import Collatz.Community.Ledger.EPeakDcThresholdsExt260

/- [lean-e] dc sign thresholds m=2136..2143 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext261-266 held unlanded at claim time, imports landed Ext260 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt267

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2136 : epeakE 5794 2136 < (1 + (8 / 3) * (2 / 3) ^ 2136) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5794) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5794) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5794 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2135) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2136) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2137) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2136) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2136 {s : ℕ} (hs : 5794 ≤ s) :
    epeakE s 2136 < (1 + (8 / 3) * (2 / 3) ^ 2136) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2136

theorem dc_neg_of_ge_m2136 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2136)) / 16 + G / (64 * 3 ^ 2136))
        + epeakE s 2136)
    (hs : 5794 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2136

theorem threshold_m2137 : epeakE 5797 2137 < (1 + (8 / 3) * (2 / 3) ^ 2137) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5797) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5797) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5797 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2136) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2137) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2138) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2137) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2137 {s : ℕ} (hs : 5797 ≤ s) :
    epeakE s 2137 < (1 + (8 / 3) * (2 / 3) ^ 2137) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2137

theorem dc_neg_of_ge_m2137 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2137)) / 16 + G / (64 * 3 ^ 2137))
        + epeakE s 2137)
    (hs : 5797 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2137

theorem threshold_m2138 : epeakE 5800 2138 < (1 + (8 / 3) * (2 / 3) ^ 2138) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5800) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5800) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5800 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2137) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2138) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2139) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2138) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2138 {s : ℕ} (hs : 5800 ≤ s) :
    epeakE s 2138 < (1 + (8 / 3) * (2 / 3) ^ 2138) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2138

theorem dc_neg_of_ge_m2138 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2138)) / 16 + G / (64 * 3 ^ 2138))
        + epeakE s 2138)
    (hs : 5800 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2138

theorem threshold_m2139 : epeakE 5803 2139 < (1 + (8 / 3) * (2 / 3) ^ 2139) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5803) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5803) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5803 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2138) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2139) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2140) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2139) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2139 {s : ℕ} (hs : 5803 ≤ s) :
    epeakE s 2139 < (1 + (8 / 3) * (2 / 3) ^ 2139) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2139

theorem dc_neg_of_ge_m2139 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2139)) / 16 + G / (64 * 3 ^ 2139))
        + epeakE s 2139)
    (hs : 5803 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2139

theorem threshold_m2140 : epeakE 5805 2140 < (1 + (8 / 3) * (2 / 3) ^ 2140) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5805) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5805) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5805 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2139) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2140) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2141) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2140) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2140 {s : ℕ} (hs : 5805 ≤ s) :
    epeakE s 2140 < (1 + (8 / 3) * (2 / 3) ^ 2140) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2140

theorem dc_neg_of_ge_m2140 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2140)) / 16 + G / (64 * 3 ^ 2140))
        + epeakE s 2140)
    (hs : 5805 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2140

theorem threshold_m2141 : epeakE 5808 2141 < (1 + (8 / 3) * (2 / 3) ^ 2141) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5808) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5808) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5808 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2140) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2141) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2142) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2141) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2141 {s : ℕ} (hs : 5808 ≤ s) :
    epeakE s 2141 < (1 + (8 / 3) * (2 / 3) ^ 2141) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2141

theorem dc_neg_of_ge_m2141 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2141)) / 16 + G / (64 * 3 ^ 2141))
        + epeakE s 2141)
    (hs : 5808 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2141

theorem threshold_m2142 : epeakE 5811 2142 < (1 + (8 / 3) * (2 / 3) ^ 2142) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5811) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5811) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5811 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2141) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2142) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2143) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2142) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2142 {s : ℕ} (hs : 5811 ≤ s) :
    epeakE s 2142 < (1 + (8 / 3) * (2 / 3) ^ 2142) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2142

theorem dc_neg_of_ge_m2142 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2142)) / 16 + G / (64 * 3 ^ 2142))
        + epeakE s 2142)
    (hs : 5811 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2142

theorem threshold_m2143 : epeakE 5813 2143 < (1 + (8 / 3) * (2 / 3) ^ 2143) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5813) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5813) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5813 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2142) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2143) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2144) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2143) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2143 {s : ℕ} (hs : 5813 ≤ s) :
    epeakE s 2143 < (1 + (8 / 3) * (2 / 3) ^ 2143) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2143

theorem dc_neg_of_ge_m2143 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2143)) / 16 + G / (64 * 3 ^ 2143))
        + epeakE s 2143)
    (hs : 5813 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2143

end CollatzConjecture.EPeakDcThresholdsExt267
