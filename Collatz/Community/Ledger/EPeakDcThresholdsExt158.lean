import Collatz.Community.Ledger.EPeakDcThresholdsExt152
/- [lean-e] dc sign thresholds m=1264..1271 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext152
(precedent Ext64 importing Ext62; statements unchanged); proof uses
only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt158

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1264 : epeakE 3432 1264 < (1 + (8 / 3) * (2 / 3) ^ 1264) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3432) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3432) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3432 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1263) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1264) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1265) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1264) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1264 {s : ℕ} (hs : 3432 ≤ s) :
    epeakE s 1264 < (1 + (8 / 3) * (2 / 3) ^ 1264) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1264

theorem dc_neg_of_ge_m1264 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1264)) / 16 + G / (64 * 3 ^ 1264))
        + epeakE s 1264)
    (hs : 3432 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1264

theorem threshold_m1265 : epeakE 3434 1265 < (1 + (8 / 3) * (2 / 3) ^ 1265) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3434) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3434) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3434 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1264) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1265) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1266) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1265) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1265 {s : ℕ} (hs : 3434 ≤ s) :
    epeakE s 1265 < (1 + (8 / 3) * (2 / 3) ^ 1265) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1265

theorem dc_neg_of_ge_m1265 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1265)) / 16 + G / (64 * 3 ^ 1265))
        + epeakE s 1265)
    (hs : 3434 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1265

theorem threshold_m1266 : epeakE 3437 1266 < (1 + (8 / 3) * (2 / 3) ^ 1266) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3437) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3437) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3437 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1265) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1266) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1267) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1266) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1266 {s : ℕ} (hs : 3437 ≤ s) :
    epeakE s 1266 < (1 + (8 / 3) * (2 / 3) ^ 1266) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1266

theorem dc_neg_of_ge_m1266 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1266)) / 16 + G / (64 * 3 ^ 1266))
        + epeakE s 1266)
    (hs : 3437 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1266

theorem threshold_m1267 : epeakE 3440 1267 < (1 + (8 / 3) * (2 / 3) ^ 1267) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3440) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3440) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3440 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1266) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1267) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1268) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1267) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1267 {s : ℕ} (hs : 3440 ≤ s) :
    epeakE s 1267 < (1 + (8 / 3) * (2 / 3) ^ 1267) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1267

theorem dc_neg_of_ge_m1267 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1267)) / 16 + G / (64 * 3 ^ 1267))
        + epeakE s 1267)
    (hs : 3440 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1267

theorem threshold_m1268 : epeakE 3443 1268 < (1 + (8 / 3) * (2 / 3) ^ 1268) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3443) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3443) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3443 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1267) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1268) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1269) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1268) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1268 {s : ℕ} (hs : 3443 ≤ s) :
    epeakE s 1268 < (1 + (8 / 3) * (2 / 3) ^ 1268) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1268

theorem dc_neg_of_ge_m1268 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1268)) / 16 + G / (64 * 3 ^ 1268))
        + epeakE s 1268)
    (hs : 3443 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1268

theorem threshold_m1269 : epeakE 3445 1269 < (1 + (8 / 3) * (2 / 3) ^ 1269) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3445) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3445) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3445 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1268) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1269) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1270) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1269) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1269 {s : ℕ} (hs : 3445 ≤ s) :
    epeakE s 1269 < (1 + (8 / 3) * (2 / 3) ^ 1269) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1269

theorem dc_neg_of_ge_m1269 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1269)) / 16 + G / (64 * 3 ^ 1269))
        + epeakE s 1269)
    (hs : 3445 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1269

theorem threshold_m1270 : epeakE 3448 1270 < (1 + (8 / 3) * (2 / 3) ^ 1270) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3448) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3448) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3448 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1269) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1270) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1271) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1270) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1270 {s : ℕ} (hs : 3448 ≤ s) :
    epeakE s 1270 < (1 + (8 / 3) * (2 / 3) ^ 1270) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1270

theorem dc_neg_of_ge_m1270 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1270)) / 16 + G / (64 * 3 ^ 1270))
        + epeakE s 1270)
    (hs : 3448 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1270

theorem threshold_m1271 : epeakE 3451 1271 < (1 + (8 / 3) * (2 / 3) ^ 1271) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3451) = ((108 / 125 : ℝ) ^ 128) ^ 26 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3451) = ((2 / 3 : ℝ) ^ 128) ^ 26 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3451 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1270) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1271) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1272) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1271) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1271 {s : ℕ} (hs : 3451 ≤ s) :
    epeakE s 1271 < (1 + (8 / 3) * (2 / 3) ^ 1271) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1271

theorem dc_neg_of_ge_m1271 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1271)) / 16 + G / (64 * 3 ^ 1271))
        + epeakE s 1271)
    (hs : 3451 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1271

end CollatzConjecture.EPeakDcThresholdsExt158
