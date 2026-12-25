import Collatz.Community.Ledger.EPeakDcThresholdsExt32

/- [lean-e] dc sign thresholds m=264..271 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers; 128-chunk exponent-split
norm_num proof. B-B0/P bounds and fac/dc identification NOT
established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt33

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m264 : epeakE 722 264 < (1 + (8 / 3) * (2 / 3) ^ 264) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 722) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 722) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 264) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 264) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (722 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (264 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (264 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m264 {s : ℕ} (hs : 722 ≤ s) :
    epeakE s 264 < (1 + (8 / 3) * (2 / 3) ^ 264) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m264

theorem dc_neg_of_ge_m264 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 264)) / 16 + G / (64 * 3 ^ 264))
        + epeakE s 264)
    (hs : 722 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m264

theorem threshold_m265 : epeakE 725 265 < (1 + (8 / 3) * (2 / 3) ^ 265) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 725) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 725) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 265) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 265) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (725 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (265 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (265 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m265 {s : ℕ} (hs : 725 ≤ s) :
    epeakE s 265 < (1 + (8 / 3) * (2 / 3) ^ 265) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m265

theorem dc_neg_of_ge_m265 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 265)) / 16 + G / (64 * 3 ^ 265))
        + epeakE s 265)
    (hs : 725 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m265

theorem threshold_m266 : epeakE 728 266 < (1 + (8 / 3) * (2 / 3) ^ 266) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 728) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 728) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 266) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 266) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (728 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (266 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (266 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m266 {s : ℕ} (hs : 728 ≤ s) :
    epeakE s 266 < (1 + (8 / 3) * (2 / 3) ^ 266) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m266

theorem dc_neg_of_ge_m266 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 266)) / 16 + G / (64 * 3 ^ 266))
        + epeakE s 266)
    (hs : 728 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m266

theorem threshold_m267 : epeakE 730 267 < (1 + (8 / 3) * (2 / 3) ^ 267) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 730) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 730) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 267) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 267) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (730 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (267 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (267 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m267 {s : ℕ} (hs : 730 ≤ s) :
    epeakE s 267 < (1 + (8 / 3) * (2 / 3) ^ 267) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m267

theorem dc_neg_of_ge_m267 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 267)) / 16 + G / (64 * 3 ^ 267))
        + epeakE s 267)
    (hs : 730 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m267

theorem threshold_m268 : epeakE 733 268 < (1 + (8 / 3) * (2 / 3) ^ 268) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 733) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 733) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 268) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 268) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (733 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (268 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (268 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m268 {s : ℕ} (hs : 733 ≤ s) :
    epeakE s 268 < (1 + (8 / 3) * (2 / 3) ^ 268) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m268

theorem dc_neg_of_ge_m268 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 268)) / 16 + G / (64 * 3 ^ 268))
        + epeakE s 268)
    (hs : 733 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m268

theorem threshold_m269 : epeakE 736 269 < (1 + (8 / 3) * (2 / 3) ^ 269) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 736) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 736) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 269) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 269) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (736 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (269 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (269 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m269 {s : ℕ} (hs : 736 ≤ s) :
    epeakE s 269 < (1 + (8 / 3) * (2 / 3) ^ 269) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m269

theorem dc_neg_of_ge_m269 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 269)) / 16 + G / (64 * 3 ^ 269))
        + epeakE s 269)
    (hs : 736 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m269

theorem threshold_m270 : epeakE 738 270 < (1 + (8 / 3) * (2 / 3) ^ 270) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 738) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 738) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 270) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 270) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (738 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (270 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (270 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m270 {s : ℕ} (hs : 738 ≤ s) :
    epeakE s 270 < (1 + (8 / 3) * (2 / 3) ^ 270) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m270

theorem dc_neg_of_ge_m270 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 270)) / 16 + G / (64 * 3 ^ 270))
        + epeakE s 270)
    (hs : 738 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m270

theorem threshold_m271 : epeakE 741 271 < (1 + (8 / 3) * (2 / 3) ^ 271) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 741) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 741) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 271) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 271) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (741 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (271 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (271 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m271 {s : ℕ} (hs : 741 ≤ s) :
    epeakE s 271 < (1 + (8 / 3) * (2 / 3) ^ 271) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m271

theorem dc_neg_of_ge_m271 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 271)) / 16 + G / (64 * 3 ^ 271))
        + epeakE s 271)
    (hs : 741 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m271

end CollatzConjecture.EPeakDcThresholdsExt33
