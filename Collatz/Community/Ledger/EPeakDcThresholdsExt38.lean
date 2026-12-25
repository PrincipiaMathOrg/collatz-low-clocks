import Collatz.Community.Ledger.EPeakDcThresholdsExt37

/- [lean-e] dc sign thresholds m=304..311 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext37; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt38

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m304 : epeakE 831 304 < (1 + (8 / 3) * (2 / 3) ^ 304) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 831) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 831) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (831 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 303) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 304) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 305) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 304) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m304 {s : ℕ} (hs : 831 ≤ s) :
    epeakE s 304 < (1 + (8 / 3) * (2 / 3) ^ 304) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m304

theorem dc_neg_of_ge_m304 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 304)) / 16 + G / (64 * 3 ^ 304))
        + epeakE s 304)
    (hs : 831 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m304

theorem threshold_m305 : epeakE 833 305 < (1 + (8 / 3) * (2 / 3) ^ 305) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 833) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 833) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (833 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 304) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 305) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 306) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 305) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m305 {s : ℕ} (hs : 833 ≤ s) :
    epeakE s 305 < (1 + (8 / 3) * (2 / 3) ^ 305) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m305

theorem dc_neg_of_ge_m305 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 305)) / 16 + G / (64 * 3 ^ 305))
        + epeakE s 305)
    (hs : 833 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m305

theorem threshold_m306 : epeakE 836 306 < (1 + (8 / 3) * (2 / 3) ^ 306) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 836) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 836) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (836 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 305) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 306) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 307) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 306) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m306 {s : ℕ} (hs : 836 ≤ s) :
    epeakE s 306 < (1 + (8 / 3) * (2 / 3) ^ 306) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m306

theorem dc_neg_of_ge_m306 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 306)) / 16 + G / (64 * 3 ^ 306))
        + epeakE s 306)
    (hs : 836 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m306

theorem threshold_m307 : epeakE 839 307 < (1 + (8 / 3) * (2 / 3) ^ 307) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 839) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 839) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (839 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 306) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 307) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 308) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 307) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m307 {s : ℕ} (hs : 839 ≤ s) :
    epeakE s 307 < (1 + (8 / 3) * (2 / 3) ^ 307) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m307

theorem dc_neg_of_ge_m307 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 307)) / 16 + G / (64 * 3 ^ 307))
        + epeakE s 307)
    (hs : 839 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m307

theorem threshold_m308 : epeakE 841 308 < (1 + (8 / 3) * (2 / 3) ^ 308) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 841) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 841) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (841 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 307) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 308) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 309) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 308) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m308 {s : ℕ} (hs : 841 ≤ s) :
    epeakE s 308 < (1 + (8 / 3) * (2 / 3) ^ 308) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m308

theorem dc_neg_of_ge_m308 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 308)) / 16 + G / (64 * 3 ^ 308))
        + epeakE s 308)
    (hs : 841 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m308

theorem threshold_m309 : epeakE 844 309 < (1 + (8 / 3) * (2 / 3) ^ 309) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 844) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 844) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (844 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 308) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 309) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 310) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 309) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m309 {s : ℕ} (hs : 844 ≤ s) :
    epeakE s 309 < (1 + (8 / 3) * (2 / 3) ^ 309) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m309

theorem dc_neg_of_ge_m309 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 309)) / 16 + G / (64 * 3 ^ 309))
        + epeakE s 309)
    (hs : 844 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m309

theorem threshold_m310 : epeakE 847 310 < (1 + (8 / 3) * (2 / 3) ^ 310) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 847) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 847) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (847 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 309) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 310) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 311) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 310) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m310 {s : ℕ} (hs : 847 ≤ s) :
    epeakE s 310 < (1 + (8 / 3) * (2 / 3) ^ 310) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m310

theorem dc_neg_of_ge_m310 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 310)) / 16 + G / (64 * 3 ^ 310))
        + epeakE s 310)
    (hs : 847 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m310

theorem threshold_m311 : epeakE 850 311 < (1 + (8 / 3) * (2 / 3) ^ 311) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 850) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 850) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (850 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 310) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 311) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 312) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 311) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m311 {s : ℕ} (hs : 850 ≤ s) :
    epeakE s 311 < (1 + (8 / 3) * (2 / 3) ^ 311) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m311

theorem dc_neg_of_ge_m311 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 311)) / 16 + G / (64 * 3 ^ 311))
        + epeakE s 311)
    (hs : 850 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m311

end CollatzConjecture.EPeakDcThresholdsExt38
