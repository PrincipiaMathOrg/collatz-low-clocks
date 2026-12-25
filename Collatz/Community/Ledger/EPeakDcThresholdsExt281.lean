import Collatz.Community.Ledger.EPeakDcThresholdsExt152
/- [lean-e] dc sign thresholds m=2248..2255 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext152
(precedent Ext64 importing Ext62; statements unchanged); proof uses
only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt281

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2248 : epeakE 6098 2248 < (1 + (8 / 3) * (2 / 3) ^ 2248) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6098) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6098) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6098 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2247) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2248) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2249) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2248) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2248 {s : ℕ} (hs : 6098 ≤ s) :
    epeakE s 2248 < (1 + (8 / 3) * (2 / 3) ^ 2248) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2248

theorem dc_neg_of_ge_m2248 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2248)) / 16 + G / (64 * 3 ^ 2248))
        + epeakE s 2248)
    (hs : 6098 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2248

theorem threshold_m2249 : epeakE 6101 2249 < (1 + (8 / 3) * (2 / 3) ^ 2249) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6101) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6101) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6101 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2248) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2249) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2250) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2249) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2249 {s : ℕ} (hs : 6101 ≤ s) :
    epeakE s 2249 < (1 + (8 / 3) * (2 / 3) ^ 2249) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2249

theorem dc_neg_of_ge_m2249 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2249)) / 16 + G / (64 * 3 ^ 2249))
        + epeakE s 2249)
    (hs : 6101 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2249

theorem threshold_m2250 : epeakE 6103 2250 < (1 + (8 / 3) * (2 / 3) ^ 2250) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6103) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6103) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6103 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2249) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2250) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2251) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2250) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2250 {s : ℕ} (hs : 6103 ≤ s) :
    epeakE s 2250 < (1 + (8 / 3) * (2 / 3) ^ 2250) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2250

theorem dc_neg_of_ge_m2250 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2250)) / 16 + G / (64 * 3 ^ 2250))
        + epeakE s 2250)
    (hs : 6103 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2250

theorem threshold_m2251 : epeakE 6106 2251 < (1 + (8 / 3) * (2 / 3) ^ 2251) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6106) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6106) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6106 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2250) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2251) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2252) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2251) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2251 {s : ℕ} (hs : 6106 ≤ s) :
    epeakE s 2251 < (1 + (8 / 3) * (2 / 3) ^ 2251) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2251

theorem dc_neg_of_ge_m2251 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2251)) / 16 + G / (64 * 3 ^ 2251))
        + epeakE s 2251)
    (hs : 6106 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2251

theorem threshold_m2252 : epeakE 6109 2252 < (1 + (8 / 3) * (2 / 3) ^ 2252) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6109) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6109) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6109 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2251) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2252) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2253) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2252) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2252 {s : ℕ} (hs : 6109 ≤ s) :
    epeakE s 2252 < (1 + (8 / 3) * (2 / 3) ^ 2252) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2252

theorem dc_neg_of_ge_m2252 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2252)) / 16 + G / (64 * 3 ^ 2252))
        + epeakE s 2252)
    (hs : 6109 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2252

theorem threshold_m2253 : epeakE 6111 2253 < (1 + (8 / 3) * (2 / 3) ^ 2253) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6111) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6111) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6111 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2252) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2253) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2254) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2253) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2253 {s : ℕ} (hs : 6111 ≤ s) :
    epeakE s 2253 < (1 + (8 / 3) * (2 / 3) ^ 2253) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2253

theorem dc_neg_of_ge_m2253 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2253)) / 16 + G / (64 * 3 ^ 2253))
        + epeakE s 2253)
    (hs : 6111 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2253

theorem threshold_m2254 : epeakE 6114 2254 < (1 + (8 / 3) * (2 / 3) ^ 2254) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6114) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6114) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6114 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2253) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2254) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2255) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2254) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2254 {s : ℕ} (hs : 6114 ≤ s) :
    epeakE s 2254 < (1 + (8 / 3) * (2 / 3) ^ 2254) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2254

theorem dc_neg_of_ge_m2254 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2254)) / 16 + G / (64 * 3 ^ 2254))
        + epeakE s 2254)
    (hs : 6114 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2254

theorem threshold_m2255 : epeakE 6117 2255 < (1 + (8 / 3) * (2 / 3) ^ 2255) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6117) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6117) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6117 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2254) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2255) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2256) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2255) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2255 {s : ℕ} (hs : 6117 ≤ s) :
    epeakE s 2255 < (1 + (8 / 3) * (2 / 3) ^ 2255) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2255

theorem dc_neg_of_ge_m2255 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2255)) / 16 + G / (64 * 3 ^ 2255))
        + epeakE s 2255)
    (hs : 6117 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2255

end CollatzConjecture.EPeakDcThresholdsExt281
