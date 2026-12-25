import Collatz.Community.Ledger.EPeakDcThresholdsExt32

/- [lean-e] dc sign thresholds m=272..279 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports Ext32 (Ext33 held by
bradley, not yet landed; proof uses only epeakE + Ext2 lemmas).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt34

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m272 : epeakE 744 272 < (1 + (8 / 3) * (2 / 3) ^ 272) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 744) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 744) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (744 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 271) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 272) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 273) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 272) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m272 {s : ℕ} (hs : 744 ≤ s) :
    epeakE s 272 < (1 + (8 / 3) * (2 / 3) ^ 272) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m272

theorem dc_neg_of_ge_m272 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 272)) / 16 + G / (64 * 3 ^ 272))
        + epeakE s 272)
    (hs : 744 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m272

theorem threshold_m273 : epeakE 747 273 < (1 + (8 / 3) * (2 / 3) ^ 273) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 747) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 747) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (747 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 272) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 273) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 274) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 273) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m273 {s : ℕ} (hs : 747 ≤ s) :
    epeakE s 273 < (1 + (8 / 3) * (2 / 3) ^ 273) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m273

theorem dc_neg_of_ge_m273 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 273)) / 16 + G / (64 * 3 ^ 273))
        + epeakE s 273)
    (hs : 747 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m273

theorem threshold_m274 : epeakE 749 274 < (1 + (8 / 3) * (2 / 3) ^ 274) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 749) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 749) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (749 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 273) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 274) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 275) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 274) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m274 {s : ℕ} (hs : 749 ≤ s) :
    epeakE s 274 < (1 + (8 / 3) * (2 / 3) ^ 274) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m274

theorem dc_neg_of_ge_m274 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 274)) / 16 + G / (64 * 3 ^ 274))
        + epeakE s 274)
    (hs : 749 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m274

theorem threshold_m275 : epeakE 752 275 < (1 + (8 / 3) * (2 / 3) ^ 275) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 752) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 752) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (752 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 274) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 275) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 276) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 275) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m275 {s : ℕ} (hs : 752 ≤ s) :
    epeakE s 275 < (1 + (8 / 3) * (2 / 3) ^ 275) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m275

theorem dc_neg_of_ge_m275 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 275)) / 16 + G / (64 * 3 ^ 275))
        + epeakE s 275)
    (hs : 752 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m275

theorem threshold_m276 : epeakE 755 276 < (1 + (8 / 3) * (2 / 3) ^ 276) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 755) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 755) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (755 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 275) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 276) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 277) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 276) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m276 {s : ℕ} (hs : 755 ≤ s) :
    epeakE s 276 < (1 + (8 / 3) * (2 / 3) ^ 276) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m276

theorem dc_neg_of_ge_m276 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 276)) / 16 + G / (64 * 3 ^ 276))
        + epeakE s 276)
    (hs : 755 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m276

theorem threshold_m277 : epeakE 757 277 < (1 + (8 / 3) * (2 / 3) ^ 277) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 757) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 757) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (757 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 276) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 277) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 278) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 277) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m277 {s : ℕ} (hs : 757 ≤ s) :
    epeakE s 277 < (1 + (8 / 3) * (2 / 3) ^ 277) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m277

theorem dc_neg_of_ge_m277 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 277)) / 16 + G / (64 * 3 ^ 277))
        + epeakE s 277)
    (hs : 757 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m277

theorem threshold_m278 : epeakE 760 278 < (1 + (8 / 3) * (2 / 3) ^ 278) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 760) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 760) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (760 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 277) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 278) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 279) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 278) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m278 {s : ℕ} (hs : 760 ≤ s) :
    epeakE s 278 < (1 + (8 / 3) * (2 / 3) ^ 278) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m278

theorem dc_neg_of_ge_m278 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 278)) / 16 + G / (64 * 3 ^ 278))
        + epeakE s 278)
    (hs : 760 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m278

theorem threshold_m279 : epeakE 763 279 < (1 + (8 / 3) * (2 / 3) ^ 279) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 763) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 763) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (763 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 278) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 279) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 280) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 279) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m279 {s : ℕ} (hs : 763 ≤ s) :
    epeakE s 279 < (1 + (8 / 3) * (2 / 3) ^ 279) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m279

theorem dc_neg_of_ge_m279 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 279)) / 16 + G / (64 * 3 ^ 279))
        + epeakE s 279)
    (hs : 763 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m279

end CollatzConjecture.EPeakDcThresholdsExt34
