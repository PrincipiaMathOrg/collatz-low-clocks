import Collatz.Community.Ledger.EPeakDcThresholdsExt48

/- [lean-e] dc sign thresholds m=392..399 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers; 128-chunk exponent-split
norm_num proof. B-B0/P bounds and fac/dc identification NOT
established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt49

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m392 : epeakE 1069 392 < (1 + (8 / 3) * (2 / 3) ^ 392) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1069) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1069) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 392) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 392) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1069 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (392 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (392 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m392 {s : ℕ} (hs : 1069 ≤ s) :
    epeakE s 392 < (1 + (8 / 3) * (2 / 3) ^ 392) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m392

theorem dc_neg_of_ge_m392 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 392)) / 16 + G / (64 * 3 ^ 392))
        + epeakE s 392)
    (hs : 1069 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m392

theorem threshold_m393 : epeakE 1072 393 < (1 + (8 / 3) * (2 / 3) ^ 393) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1072) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1072) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 393) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 393) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1072 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (393 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (393 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m393 {s : ℕ} (hs : 1072 ≤ s) :
    epeakE s 393 < (1 + (8 / 3) * (2 / 3) ^ 393) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m393

theorem dc_neg_of_ge_m393 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 393)) / 16 + G / (64 * 3 ^ 393))
        + epeakE s 393)
    (hs : 1072 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m393

theorem threshold_m394 : epeakE 1074 394 < (1 + (8 / 3) * (2 / 3) ^ 394) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1074) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1074) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 394) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 394) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1074 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (394 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (394 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m394 {s : ℕ} (hs : 1074 ≤ s) :
    epeakE s 394 < (1 + (8 / 3) * (2 / 3) ^ 394) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m394

theorem dc_neg_of_ge_m394 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 394)) / 16 + G / (64 * 3 ^ 394))
        + epeakE s 394)
    (hs : 1074 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m394

theorem threshold_m395 : epeakE 1077 395 < (1 + (8 / 3) * (2 / 3) ^ 395) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1077) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1077) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 395) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 395) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1077 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (395 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (395 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m395 {s : ℕ} (hs : 1077 ≤ s) :
    epeakE s 395 < (1 + (8 / 3) * (2 / 3) ^ 395) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m395

theorem dc_neg_of_ge_m395 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 395)) / 16 + G / (64 * 3 ^ 395))
        + epeakE s 395)
    (hs : 1077 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m395

theorem threshold_m396 : epeakE 1080 396 < (1 + (8 / 3) * (2 / 3) ^ 396) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1080) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1080) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 396) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 396) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1080 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (396 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (396 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m396 {s : ℕ} (hs : 1080 ≤ s) :
    epeakE s 396 < (1 + (8 / 3) * (2 / 3) ^ 396) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m396

theorem dc_neg_of_ge_m396 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 396)) / 16 + G / (64 * 3 ^ 396))
        + epeakE s 396)
    (hs : 1080 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m396

theorem threshold_m397 : epeakE 1083 397 < (1 + (8 / 3) * (2 / 3) ^ 397) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1083) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1083) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 397) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 397) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1083 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (397 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (397 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m397 {s : ℕ} (hs : 1083 ≤ s) :
    epeakE s 397 < (1 + (8 / 3) * (2 / 3) ^ 397) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m397

theorem dc_neg_of_ge_m397 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 397)) / 16 + G / (64 * 3 ^ 397))
        + epeakE s 397)
    (hs : 1083 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m397

theorem threshold_m398 : epeakE 1085 398 < (1 + (8 / 3) * (2 / 3) ^ 398) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1085) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1085) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 398) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 398) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1085 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (398 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (398 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m398 {s : ℕ} (hs : 1085 ≤ s) :
    epeakE s 398 < (1 + (8 / 3) * (2 / 3) ^ 398) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m398

theorem dc_neg_of_ge_m398 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 398)) / 16 + G / (64 * 3 ^ 398))
        + epeakE s 398)
    (hs : 1085 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m398

theorem threshold_m399 : epeakE 1088 399 < (1 + (8 / 3) * (2 / 3) ^ 399) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1088) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1088) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 399) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 399) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1088 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (399 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (399 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m399 {s : ℕ} (hs : 1088 ≤ s) :
    epeakE s 399 < (1 + (8 / 3) * (2 / 3) ^ 399) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m399

theorem dc_neg_of_ge_m399 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 399)) / 16 + G / (64 * 3 ^ 399))
        + epeakE s 399)
    (hs : 1088 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m399

end CollatzConjecture.EPeakDcThresholdsExt49
