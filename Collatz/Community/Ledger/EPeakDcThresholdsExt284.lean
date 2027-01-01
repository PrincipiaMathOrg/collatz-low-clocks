import Collatz.Community.Ledger.EPeakDcThresholdsExt274

-- [lean-e] dc sign thresholds m=2272..2279 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt274; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt284

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2272 : epeakE 6163 2272 < (1 + (8 / 3) * (2 / 3) ^ 2272) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6163) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6163) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6165) = (((2 : ℝ)) ^ 128) ^ 48 * ((2 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2271) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2272) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2273) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2272) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2272 {s : ℕ} (hs : 6163 ≤ s) :
    epeakE s 2272 < (1 + (8 / 3) * (2 / 3) ^ 2272) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2272

theorem dc_neg_of_ge_m2272 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2272)) / 16 + G / (64 * 3 ^ 2272))
        + epeakE s 2272)
    (hs : 6163 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2272

theorem threshold_m2273 : epeakE 6166 2273 < (1 + (8 / 3) * (2 / 3) ^ 2273) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6166) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6166) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6168) = (((2 : ℝ)) ^ 128) ^ 48 * ((2 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2272) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2273) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2274) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2273) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2273 {s : ℕ} (hs : 6166 ≤ s) :
    epeakE s 2273 < (1 + (8 / 3) * (2 / 3) ^ 2273) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2273

theorem dc_neg_of_ge_m2273 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2273)) / 16 + G / (64 * 3 ^ 2273))
        + epeakE s 2273)
    (hs : 6166 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2273

theorem threshold_m2274 : epeakE 6168 2274 < (1 + (8 / 3) * (2 / 3) ^ 2274) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6168) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6168) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6170) = (((2 : ℝ)) ^ 128) ^ 48 * ((2 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2273) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2274) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2275) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2274) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2274 {s : ℕ} (hs : 6168 ≤ s) :
    epeakE s 2274 < (1 + (8 / 3) * (2 / 3) ^ 2274) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2274

theorem dc_neg_of_ge_m2274 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2274)) / 16 + G / (64 * 3 ^ 2274))
        + epeakE s 2274)
    (hs : 6168 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2274

theorem threshold_m2275 : epeakE 6171 2275 < (1 + (8 / 3) * (2 / 3) ^ 2275) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6171) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6171) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6173) = (((2 : ℝ)) ^ 128) ^ 48 * ((2 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2274) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2275) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2276) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2275) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2275 {s : ℕ} (hs : 6171 ≤ s) :
    epeakE s 2275 < (1 + (8 / 3) * (2 / 3) ^ 2275) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2275

theorem dc_neg_of_ge_m2275 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2275)) / 16 + G / (64 * 3 ^ 2275))
        + epeakE s 2275)
    (hs : 6171 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2275

theorem threshold_m2276 : epeakE 6174 2276 < (1 + (8 / 3) * (2 / 3) ^ 2276) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6174) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6174) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6176) = (((2 : ℝ)) ^ 128) ^ 48 * ((2 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2275) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2276) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2277) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2276) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2276 {s : ℕ} (hs : 6174 ≤ s) :
    epeakE s 2276 < (1 + (8 / 3) * (2 / 3) ^ 2276) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2276

theorem dc_neg_of_ge_m2276 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2276)) / 16 + G / (64 * 3 ^ 2276))
        + epeakE s 2276)
    (hs : 6174 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2276

theorem threshold_m2277 : epeakE 6176 2277 < (1 + (8 / 3) * (2 / 3) ^ 2277) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6176) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6176) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6178) = (((2 : ℝ)) ^ 128) ^ 48 * ((2 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2276) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2277) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2278) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2277) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2277 {s : ℕ} (hs : 6176 ≤ s) :
    epeakE s 2277 < (1 + (8 / 3) * (2 / 3) ^ 2277) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2277

theorem dc_neg_of_ge_m2277 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2277)) / 16 + G / (64 * 3 ^ 2277))
        + epeakE s 2277)
    (hs : 6176 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2277

theorem threshold_m2278 : epeakE 6179 2278 < (1 + (8 / 3) * (2 / 3) ^ 2278) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6179) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6179) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6181) = (((2 : ℝ)) ^ 128) ^ 48 * ((2 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2277) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2278) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2279) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2278) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2278 {s : ℕ} (hs : 6179 ≤ s) :
    epeakE s 2278 < (1 + (8 / 3) * (2 / 3) ^ 2278) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2278

theorem dc_neg_of_ge_m2278 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2278)) / 16 + G / (64 * 3 ^ 2278))
        + epeakE s 2278)
    (hs : 6179 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2278

theorem threshold_m2279 : epeakE 6182 2279 < (1 + (8 / 3) * (2 / 3) ^ 2279) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6182) = (((108 / 125 : ℝ)) ^ 128) ^ 48 * ((108 / 125 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6182) = (((2 / 3 : ℝ)) ^ 128) ^ 48 * ((2 / 3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 6184) = (((2 : ℝ)) ^ 128) ^ 48 * ((2 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2278) = (((2 : ℝ)) ^ 128) ^ 17 * ((2 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2279) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2280) = (((3 : ℝ)) ^ 128) ^ 17 * ((3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2279) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2279 {s : ℕ} (hs : 6182 ≤ s) :
    epeakE s 2279 < (1 + (8 / 3) * (2 / 3) ^ 2279) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2279

theorem dc_neg_of_ge_m2279 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2279)) / 16 + G / (64 * 3 ^ 2279))
        + epeakE s 2279)
    (hs : 6182 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2279

end CollatzConjecture.EPeakDcThresholdsExt284
