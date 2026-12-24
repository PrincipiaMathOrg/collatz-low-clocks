import Collatz.Community.Ledger.EPeakDcThresholdsExt148

/- [lean-e] dc sign thresholds m=1248..1255 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt156

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1248 : epeakE 3388 1248 < (1 + (8 / 3) * (2 / 3) ^ 1248) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3388) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3388) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3388 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1247) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1248) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1249) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1248) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1248 {s : ℕ} (hs : 3388 ≤ s) :
    epeakE s 1248 < (1 + (8 / 3) * (2 / 3) ^ 1248) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1248

theorem dc_neg_of_ge_m1248 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1248)) / 16 + G / (64 * 3 ^ 1248))
        + epeakE s 1248)
    (hs : 3388 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1248

theorem threshold_m1249 : epeakE 3391 1249 < (1 + (8 / 3) * (2 / 3) ^ 1249) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3391) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3391) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3391 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1248) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1249) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1250) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1249) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1249 {s : ℕ} (hs : 3391 ≤ s) :
    epeakE s 1249 < (1 + (8 / 3) * (2 / 3) ^ 1249) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1249

theorem dc_neg_of_ge_m1249 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1249)) / 16 + G / (64 * 3 ^ 1249))
        + epeakE s 1249)
    (hs : 3391 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1249

theorem threshold_m1250 : epeakE 3394 1250 < (1 + (8 / 3) * (2 / 3) ^ 1250) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3394) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3394) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3394 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1249) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1250) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1251) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1250) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1250 {s : ℕ} (hs : 3394 ≤ s) :
    epeakE s 1250 < (1 + (8 / 3) * (2 / 3) ^ 1250) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1250

theorem dc_neg_of_ge_m1250 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1250)) / 16 + G / (64 * 3 ^ 1250))
        + epeakE s 1250)
    (hs : 3394 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1250

theorem threshold_m1251 : epeakE 3396 1251 < (1 + (8 / 3) * (2 / 3) ^ 1251) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3396) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3396) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3396 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1250) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1251) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1252) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1251) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1251 {s : ℕ} (hs : 3396 ≤ s) :
    epeakE s 1251 < (1 + (8 / 3) * (2 / 3) ^ 1251) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1251

theorem dc_neg_of_ge_m1251 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1251)) / 16 + G / (64 * 3 ^ 1251))
        + epeakE s 1251)
    (hs : 3396 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1251

theorem threshold_m1252 : epeakE 3399 1252 < (1 + (8 / 3) * (2 / 3) ^ 1252) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3399) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3399) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3399 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1251) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1252) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1253) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1252) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1252 {s : ℕ} (hs : 3399 ≤ s) :
    epeakE s 1252 < (1 + (8 / 3) * (2 / 3) ^ 1252) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1252

theorem dc_neg_of_ge_m1252 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1252)) / 16 + G / (64 * 3 ^ 1252))
        + epeakE s 1252)
    (hs : 3399 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1252

theorem threshold_m1253 : epeakE 3402 1253 < (1 + (8 / 3) * (2 / 3) ^ 1253) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3402) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3402) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3402 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1252) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1253) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1254) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1253) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1253 {s : ℕ} (hs : 3402 ≤ s) :
    epeakE s 1253 < (1 + (8 / 3) * (2 / 3) ^ 1253) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1253

theorem dc_neg_of_ge_m1253 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1253)) / 16 + G / (64 * 3 ^ 1253))
        + epeakE s 1253)
    (hs : 3402 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1253

theorem threshold_m1254 : epeakE 3405 1254 < (1 + (8 / 3) * (2 / 3) ^ 1254) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3405) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3405) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3405 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1253) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1254) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1255) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1254) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1254 {s : ℕ} (hs : 3405 ≤ s) :
    epeakE s 1254 < (1 + (8 / 3) * (2 / 3) ^ 1254) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1254

theorem dc_neg_of_ge_m1254 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1254)) / 16 + G / (64 * 3 ^ 1254))
        + epeakE s 1254)
    (hs : 3405 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1254

theorem threshold_m1255 : epeakE 3407 1255 < (1 + (8 / 3) * (2 / 3) ^ 1255) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3407) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3407) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3407 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1254) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1255) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1256) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1255) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1255 {s : ℕ} (hs : 3407 ≤ s) :
    epeakE s 1255 < (1 + (8 / 3) * (2 / 3) ^ 1255) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1255

theorem dc_neg_of_ge_m1255 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1255)) / 16 + G / (64 * 3 ^ 1255))
        + epeakE s 1255)
    (hs : 3407 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1255

end CollatzConjecture.EPeakDcThresholdsExt156
