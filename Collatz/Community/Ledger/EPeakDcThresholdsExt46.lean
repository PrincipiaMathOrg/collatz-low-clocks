import Collatz.Community.Ledger.EPeakDcThresholdsExt45

/- [lean-e] dc sign thresholds m=368..375 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext45; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt46

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m368 : epeakE 1004 368 < (1 + (8 / 3) * (2 / 3) ^ 368) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1004) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1004) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1004 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 367) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 368) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 369) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 368) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m368 {s : ℕ} (hs : 1004 ≤ s) :
    epeakE s 368 < (1 + (8 / 3) * (2 / 3) ^ 368) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m368

theorem dc_neg_of_ge_m368 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 368)) / 16 + G / (64 * 3 ^ 368))
        + epeakE s 368)
    (hs : 1004 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m368

theorem threshold_m369 : epeakE 1007 369 < (1 + (8 / 3) * (2 / 3) ^ 369) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1007) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1007) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1007 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 368) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 369) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 370) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 369) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m369 {s : ℕ} (hs : 1007 ≤ s) :
    epeakE s 369 < (1 + (8 / 3) * (2 / 3) ^ 369) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m369

theorem dc_neg_of_ge_m369 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 369)) / 16 + G / (64 * 3 ^ 369))
        + epeakE s 369)
    (hs : 1007 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m369

theorem threshold_m370 : epeakE 1009 370 < (1 + (8 / 3) * (2 / 3) ^ 370) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1009) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1009) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1009 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 369) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 370) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 371) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 370) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m370 {s : ℕ} (hs : 1009 ≤ s) :
    epeakE s 370 < (1 + (8 / 3) * (2 / 3) ^ 370) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m370

theorem dc_neg_of_ge_m370 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 370)) / 16 + G / (64 * 3 ^ 370))
        + epeakE s 370)
    (hs : 1009 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m370

theorem threshold_m371 : epeakE 1012 371 < (1 + (8 / 3) * (2 / 3) ^ 371) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1012) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1012) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1012 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 370) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 371) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 372) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 371) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m371 {s : ℕ} (hs : 1012 ≤ s) :
    epeakE s 371 < (1 + (8 / 3) * (2 / 3) ^ 371) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m371

theorem dc_neg_of_ge_m371 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 371)) / 16 + G / (64 * 3 ^ 371))
        + epeakE s 371)
    (hs : 1012 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m371

theorem threshold_m372 : epeakE 1015 372 < (1 + (8 / 3) * (2 / 3) ^ 372) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1015) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1015) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1015 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 371) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 372) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 373) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 372) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m372 {s : ℕ} (hs : 1015 ≤ s) :
    epeakE s 372 < (1 + (8 / 3) * (2 / 3) ^ 372) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m372

theorem dc_neg_of_ge_m372 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 372)) / 16 + G / (64 * 3 ^ 372))
        + epeakE s 372)
    (hs : 1015 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m372

theorem threshold_m373 : epeakE 1018 373 < (1 + (8 / 3) * (2 / 3) ^ 373) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1018) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1018) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1018 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 372) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 373) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 374) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 373) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m373 {s : ℕ} (hs : 1018 ≤ s) :
    epeakE s 373 < (1 + (8 / 3) * (2 / 3) ^ 373) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m373

theorem dc_neg_of_ge_m373 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 373)) / 16 + G / (64 * 3 ^ 373))
        + epeakE s 373)
    (hs : 1018 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m373

theorem threshold_m374 : epeakE 1020 374 < (1 + (8 / 3) * (2 / 3) ^ 374) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1020) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1020) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1020 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 373) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 374) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 375) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 374) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m374 {s : ℕ} (hs : 1020 ≤ s) :
    epeakE s 374 < (1 + (8 / 3) * (2 / 3) ^ 374) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m374

theorem dc_neg_of_ge_m374 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 374)) / 16 + G / (64 * 3 ^ 374))
        + epeakE s 374)
    (hs : 1020 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m374

theorem threshold_m375 : epeakE 1023 375 < (1 + (8 / 3) * (2 / 3) ^ 375) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1023) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1023) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1023 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 129 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 374) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 375) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 376) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 375) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m375 {s : ℕ} (hs : 1023 ≤ s) :
    epeakE s 375 < (1 + (8 / 3) * (2 / 3) ^ 375) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m375

theorem dc_neg_of_ge_m375 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 375)) / 16 + G / (64 * 3 ^ 375))
        + epeakE s 375)
    (hs : 1023 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m375

end CollatzConjecture.EPeakDcThresholdsExt46
