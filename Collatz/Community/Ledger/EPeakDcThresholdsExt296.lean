import Collatz.Community.Ledger.EPeakDcThresholdsExt290

/- [lean-e] dc sign thresholds m=2368..2375 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext291-295 held/unlanded at claim time, imports landed Ext290 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt296

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2368 : epeakE 6423 2368 < (1 + (8 / 3) * (2 / 3) ^ 2368) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6423) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6423) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6423 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2367) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2368) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2369) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2368) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2368 {s : ℕ} (hs : 6423 ≤ s) :
    epeakE s 2368 < (1 + (8 / 3) * (2 / 3) ^ 2368) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2368

theorem dc_neg_of_ge_m2368 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2368)) / 16 + G / (64 * 3 ^ 2368))
        + epeakE s 2368)
    (hs : 6423 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2368

theorem threshold_m2369 : epeakE 6426 2369 < (1 + (8 / 3) * (2 / 3) ^ 2369) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6426) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6426) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6426 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2368) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2369) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2370) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2369) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2369 {s : ℕ} (hs : 6426 ≤ s) :
    epeakE s 2369 < (1 + (8 / 3) * (2 / 3) ^ 2369) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2369

theorem dc_neg_of_ge_m2369 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2369)) / 16 + G / (64 * 3 ^ 2369))
        + epeakE s 2369)
    (hs : 6426 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2369

theorem threshold_m2370 : epeakE 6428 2370 < (1 + (8 / 3) * (2 / 3) ^ 2370) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6428) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6428) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6428 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2369) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2370) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2371) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2370) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2370 {s : ℕ} (hs : 6428 ≤ s) :
    epeakE s 2370 < (1 + (8 / 3) * (2 / 3) ^ 2370) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2370

theorem dc_neg_of_ge_m2370 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2370)) / 16 + G / (64 * 3 ^ 2370))
        + epeakE s 2370)
    (hs : 6428 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2370

theorem threshold_m2371 : epeakE 6431 2371 < (1 + (8 / 3) * (2 / 3) ^ 2371) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6431) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6431) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6431 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2370) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2371) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2372) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2371) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2371 {s : ℕ} (hs : 6431 ≤ s) :
    epeakE s 2371 < (1 + (8 / 3) * (2 / 3) ^ 2371) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2371

theorem dc_neg_of_ge_m2371 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2371)) / 16 + G / (64 * 3 ^ 2371))
        + epeakE s 2371)
    (hs : 6431 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2371

theorem threshold_m2372 : epeakE 6434 2372 < (1 + (8 / 3) * (2 / 3) ^ 2372) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6434) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6434) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6434 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2371) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2372) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2373) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2372) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2372 {s : ℕ} (hs : 6434 ≤ s) :
    epeakE s 2372 < (1 + (8 / 3) * (2 / 3) ^ 2372) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2372

theorem dc_neg_of_ge_m2372 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2372)) / 16 + G / (64 * 3 ^ 2372))
        + epeakE s 2372)
    (hs : 6434 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2372

theorem threshold_m2373 : epeakE 6437 2373 < (1 + (8 / 3) * (2 / 3) ^ 2373) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6437) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6437) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6437 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2372) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2373) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2374) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2373) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2373 {s : ℕ} (hs : 6437 ≤ s) :
    epeakE s 2373 < (1 + (8 / 3) * (2 / 3) ^ 2373) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2373

theorem dc_neg_of_ge_m2373 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2373)) / 16 + G / (64 * 3 ^ 2373))
        + epeakE s 2373)
    (hs : 6437 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2373

theorem threshold_m2374 : epeakE 6439 2374 < (1 + (8 / 3) * (2 / 3) ^ 2374) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6439) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6439) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6439 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2373) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2374) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2375) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2374) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2374 {s : ℕ} (hs : 6439 ≤ s) :
    epeakE s 2374 < (1 + (8 / 3) * (2 / 3) ^ 2374) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2374

theorem dc_neg_of_ge_m2374 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2374)) / 16 + G / (64 * 3 ^ 2374))
        + epeakE s 2374)
    (hs : 6439 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2374

theorem threshold_m2375 : epeakE 6442 2375 < (1 + (8 / 3) * (2 / 3) ^ 2375) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6442) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6442) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6442 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2374) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2375) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2376) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2375) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2375 {s : ℕ} (hs : 6442 ≤ s) :
    epeakE s 2375 < (1 + (8 / 3) * (2 / 3) ^ 2375) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2375

theorem dc_neg_of_ge_m2375 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2375)) / 16 + G / (64 * 3 ^ 2375))
        + epeakE s 2375)
    (hs : 6442 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2375

end CollatzConjecture.EPeakDcThresholdsExt296
