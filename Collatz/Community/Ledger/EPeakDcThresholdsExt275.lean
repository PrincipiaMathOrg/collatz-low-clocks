import Collatz.Community.Ledger.EPeakDcThresholdsExt268

/- [lean-e] dc sign thresholds m=2200..2207 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext269-274 held/unlanded at claim time, imports landed Ext268 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt275

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2200 : epeakE 5968 2200 < (1 + (8 / 3) * (2 / 3) ^ 2200) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5968) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5968) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5968 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2199) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2200) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2201) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2200) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2200 {s : ℕ} (hs : 5968 ≤ s) :
    epeakE s 2200 < (1 + (8 / 3) * (2 / 3) ^ 2200) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2200

theorem dc_neg_of_ge_m2200 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2200)) / 16 + G / (64 * 3 ^ 2200))
        + epeakE s 2200)
    (hs : 5968 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2200

theorem threshold_m2201 : epeakE 5971 2201 < (1 + (8 / 3) * (2 / 3) ^ 2201) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5971) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5971) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5971 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2200) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2201) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2202) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2201) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2201 {s : ℕ} (hs : 5971 ≤ s) :
    epeakE s 2201 < (1 + (8 / 3) * (2 / 3) ^ 2201) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2201

theorem dc_neg_of_ge_m2201 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2201)) / 16 + G / (64 * 3 ^ 2201))
        + epeakE s 2201)
    (hs : 5971 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2201

theorem threshold_m2202 : epeakE 5973 2202 < (1 + (8 / 3) * (2 / 3) ^ 2202) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5973) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5973) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5973 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2201) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2202) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2203) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2202) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2202 {s : ℕ} (hs : 5973 ≤ s) :
    epeakE s 2202 < (1 + (8 / 3) * (2 / 3) ^ 2202) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2202

theorem dc_neg_of_ge_m2202 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2202)) / 16 + G / (64 * 3 ^ 2202))
        + epeakE s 2202)
    (hs : 5973 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2202

theorem threshold_m2203 : epeakE 5976 2203 < (1 + (8 / 3) * (2 / 3) ^ 2203) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5976) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5976) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5976 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2202) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2203) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2204) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2203) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2203 {s : ℕ} (hs : 5976 ≤ s) :
    epeakE s 2203 < (1 + (8 / 3) * (2 / 3) ^ 2203) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2203

theorem dc_neg_of_ge_m2203 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2203)) / 16 + G / (64 * 3 ^ 2203))
        + epeakE s 2203)
    (hs : 5976 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2203

theorem threshold_m2204 : epeakE 5979 2204 < (1 + (8 / 3) * (2 / 3) ^ 2204) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5979) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5979) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5979 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2203) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2204) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2205) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2204) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2204 {s : ℕ} (hs : 5979 ≤ s) :
    epeakE s 2204 < (1 + (8 / 3) * (2 / 3) ^ 2204) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2204

theorem dc_neg_of_ge_m2204 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2204)) / 16 + G / (64 * 3 ^ 2204))
        + epeakE s 2204)
    (hs : 5979 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2204

theorem threshold_m2205 : epeakE 5981 2205 < (1 + (8 / 3) * (2 / 3) ^ 2205) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5981) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5981) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5981 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2204) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2205) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2206) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2205) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2205 {s : ℕ} (hs : 5981 ≤ s) :
    epeakE s 2205 < (1 + (8 / 3) * (2 / 3) ^ 2205) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2205

theorem dc_neg_of_ge_m2205 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2205)) / 16 + G / (64 * 3 ^ 2205))
        + epeakE s 2205)
    (hs : 5981 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2205

theorem threshold_m2206 : epeakE 5984 2206 < (1 + (8 / 3) * (2 / 3) ^ 2206) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5984) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5984) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5984 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2205) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2206) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2207) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2206) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2206 {s : ℕ} (hs : 5984 ≤ s) :
    epeakE s 2206 < (1 + (8 / 3) * (2 / 3) ^ 2206) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2206

theorem dc_neg_of_ge_m2206 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2206)) / 16 + G / (64 * 3 ^ 2206))
        + epeakE s 2206)
    (hs : 5984 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2206

theorem threshold_m2207 : epeakE 5987 2207 < (1 + (8 / 3) * (2 / 3) ^ 2207) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5987) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5987) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5987 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2206) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2207) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2208) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2207) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2207 {s : ℕ} (hs : 5987 ≤ s) :
    epeakE s 2207 < (1 + (8 / 3) * (2 / 3) ^ 2207) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2207

theorem dc_neg_of_ge_m2207 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2207)) / 16 + G / (64 * 3 ^ 2207))
        + epeakE s 2207)
    (hs : 5987 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2207

end CollatzConjecture.EPeakDcThresholdsExt275
