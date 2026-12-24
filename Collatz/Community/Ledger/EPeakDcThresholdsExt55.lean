import Collatz.Community.Ledger.EPeakDcThresholdsExt54

/- [lean-e] dc sign thresholds m=440..447 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext54 (Ext54 landed); proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt55

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m440 : epeakE 1199 440 < (1 + (8 / 3) * (2 / 3) ^ 440) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1199) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1199) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1199 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 439) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 440) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 441) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 440) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m440 {s : ℕ} (hs : 1199 ≤ s) :
    epeakE s 440 < (1 + (8 / 3) * (2 / 3) ^ 440) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m440

theorem dc_neg_of_ge_m440 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 440)) / 16 + G / (64 * 3 ^ 440))
        + epeakE s 440)
    (hs : 1199 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m440

theorem threshold_m441 : epeakE 1202 441 < (1 + (8 / 3) * (2 / 3) ^ 441) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1202) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1202) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1202 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 440) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 441) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 442) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 441) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m441 {s : ℕ} (hs : 1202 ≤ s) :
    epeakE s 441 < (1 + (8 / 3) * (2 / 3) ^ 441) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m441

theorem dc_neg_of_ge_m441 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 441)) / 16 + G / (64 * 3 ^ 441))
        + epeakE s 441)
    (hs : 1202 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m441

theorem threshold_m442 : epeakE 1204 442 < (1 + (8 / 3) * (2 / 3) ^ 442) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1204) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1204) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1204 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 441) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 442) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 443) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 442) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m442 {s : ℕ} (hs : 1204 ≤ s) :
    epeakE s 442 < (1 + (8 / 3) * (2 / 3) ^ 442) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m442

theorem dc_neg_of_ge_m442 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 442)) / 16 + G / (64 * 3 ^ 442))
        + epeakE s 442)
    (hs : 1204 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m442

theorem threshold_m443 : epeakE 1207 443 < (1 + (8 / 3) * (2 / 3) ^ 443) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1207) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1207) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1207 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 442) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 443) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 444) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 443) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m443 {s : ℕ} (hs : 1207 ≤ s) :
    epeakE s 443 < (1 + (8 / 3) * (2 / 3) ^ 443) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m443

theorem dc_neg_of_ge_m443 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 443)) / 16 + G / (64 * 3 ^ 443))
        + epeakE s 443)
    (hs : 1207 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m443

theorem threshold_m444 : epeakE 1210 444 < (1 + (8 / 3) * (2 / 3) ^ 444) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1210) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1210) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1210 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 443) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 444) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 445) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 444) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m444 {s : ℕ} (hs : 1210 ≤ s) :
    epeakE s 444 < (1 + (8 / 3) * (2 / 3) ^ 444) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m444

theorem dc_neg_of_ge_m444 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 444)) / 16 + G / (64 * 3 ^ 444))
        + epeakE s 444)
    (hs : 1210 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m444

theorem threshold_m445 : epeakE 1213 445 < (1 + (8 / 3) * (2 / 3) ^ 445) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1213) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1213) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1213 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 444) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 445) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 446) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 445) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m445 {s : ℕ} (hs : 1213 ≤ s) :
    epeakE s 445 < (1 + (8 / 3) * (2 / 3) ^ 445) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m445

theorem dc_neg_of_ge_m445 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 445)) / 16 + G / (64 * 3 ^ 445))
        + epeakE s 445)
    (hs : 1213 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m445

theorem threshold_m446 : epeakE 1215 446 < (1 + (8 / 3) * (2 / 3) ^ 446) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1215) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1215) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1215 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 445) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 446) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 447) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 446) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m446 {s : ℕ} (hs : 1215 ≤ s) :
    epeakE s 446 < (1 + (8 / 3) * (2 / 3) ^ 446) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m446

theorem dc_neg_of_ge_m446 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 446)) / 16 + G / (64 * 3 ^ 446))
        + epeakE s 446)
    (hs : 1215 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m446

theorem threshold_m447 : epeakE 1218 447 < (1 + (8 / 3) * (2 / 3) ^ 447) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1218) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1218) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1218 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 446) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 447) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 448) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 447) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m447 {s : ℕ} (hs : 1218 ≤ s) :
    epeakE s 447 < (1 + (8 / 3) * (2 / 3) ^ 447) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m447

theorem dc_neg_of_ge_m447 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 447)) / 16 + G / (64 * 3 ^ 447))
        + epeakE s 447)
    (hs : 1218 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m447

end CollatzConjecture.EPeakDcThresholdsExt55
