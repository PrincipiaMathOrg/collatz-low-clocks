import Collatz.Community.Ledger.EPeakDcThresholdsExt280

/- [lean-e] dc sign thresholds m=2304..2311 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt280; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt288

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2304 : epeakE 6250 2304 < (1 + (8 / 3) * (2 / 3) ^ 2304) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6250) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6250) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6250 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2303) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2304) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2305) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2304) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2304 {s : ℕ} (hs : 6250 ≤ s) :
    epeakE s 2304 < (1 + (8 / 3) * (2 / 3) ^ 2304) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2304

theorem dc_neg_of_ge_m2304 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2304)) / 16 + G / (64 * 3 ^ 2304))
        + epeakE s 2304)
    (hs : 6250 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2304

theorem threshold_m2305 : epeakE 6252 2305 < (1 + (8 / 3) * (2 / 3) ^ 2305) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6252) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6252) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6252 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2304) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2305) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2306) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2305) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2305 {s : ℕ} (hs : 6252 ≤ s) :
    epeakE s 2305 < (1 + (8 / 3) * (2 / 3) ^ 2305) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2305

theorem dc_neg_of_ge_m2305 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2305)) / 16 + G / (64 * 3 ^ 2305))
        + epeakE s 2305)
    (hs : 6252 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2305

theorem threshold_m2306 : epeakE 6255 2306 < (1 + (8 / 3) * (2 / 3) ^ 2306) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6255) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6255) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6255 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2305) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2306) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2307) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2306) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2306 {s : ℕ} (hs : 6255 ≤ s) :
    epeakE s 2306 < (1 + (8 / 3) * (2 / 3) ^ 2306) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2306

theorem dc_neg_of_ge_m2306 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2306)) / 16 + G / (64 * 3 ^ 2306))
        + epeakE s 2306)
    (hs : 6255 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2306

theorem threshold_m2307 : epeakE 6258 2307 < (1 + (8 / 3) * (2 / 3) ^ 2307) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6258) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6258) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6258 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2306) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2307) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2308) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2307) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2307 {s : ℕ} (hs : 6258 ≤ s) :
    epeakE s 2307 < (1 + (8 / 3) * (2 / 3) ^ 2307) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2307

theorem dc_neg_of_ge_m2307 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2307)) / 16 + G / (64 * 3 ^ 2307))
        + epeakE s 2307)
    (hs : 6258 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2307

theorem threshold_m2308 : epeakE 6260 2308 < (1 + (8 / 3) * (2 / 3) ^ 2308) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6260) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6260) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6260 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2307) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2308) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2309) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2308) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2308 {s : ℕ} (hs : 6260 ≤ s) :
    epeakE s 2308 < (1 + (8 / 3) * (2 / 3) ^ 2308) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2308

theorem dc_neg_of_ge_m2308 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2308)) / 16 + G / (64 * 3 ^ 2308))
        + epeakE s 2308)
    (hs : 6260 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2308

theorem threshold_m2309 : epeakE 6263 2309 < (1 + (8 / 3) * (2 / 3) ^ 2309) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6263) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6263) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6263 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2308) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2309) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2310) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2309) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2309 {s : ℕ} (hs : 6263 ≤ s) :
    epeakE s 2309 < (1 + (8 / 3) * (2 / 3) ^ 2309) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2309

theorem dc_neg_of_ge_m2309 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2309)) / 16 + G / (64 * 3 ^ 2309))
        + epeakE s 2309)
    (hs : 6263 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2309

theorem threshold_m2310 : epeakE 6266 2310 < (1 + (8 / 3) * (2 / 3) ^ 2310) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6266) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6266) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6266 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2309) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2310) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2311) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2310) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2310 {s : ℕ} (hs : 6266 ≤ s) :
    epeakE s 2310 < (1 + (8 / 3) * (2 / 3) ^ 2310) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2310

theorem dc_neg_of_ge_m2310 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2310)) / 16 + G / (64 * 3 ^ 2310))
        + epeakE s 2310)
    (hs : 6266 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2310

theorem threshold_m2311 : epeakE 6269 2311 < (1 + (8 / 3) * (2 / 3) ^ 2311) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6269) = ((108 / 125 : ℝ) ^ 128) ^ 48 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6269) = ((2 / 3 : ℝ) ^ 128) ^ 48 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6269 + 2)) = ((2 : ℝ) ^ 128) ^ 48 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2310) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2311) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2312) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2311) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2311 {s : ℕ} (hs : 6269 ≤ s) :
    epeakE s 2311 < (1 + (8 / 3) * (2 / 3) ^ 2311) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2311

theorem dc_neg_of_ge_m2311 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2311)) / 16 + G / (64 * 3 ^ 2311))
        + epeakE s 2311)
    (hs : 6269 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2311

end CollatzConjecture.EPeakDcThresholdsExt288
