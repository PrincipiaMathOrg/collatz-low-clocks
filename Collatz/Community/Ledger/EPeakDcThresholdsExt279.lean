import Collatz.Community.Ledger.EPeakDcThresholdsExt269

/- [lean-e] dc sign thresholds m=2232..2239 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt269; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt279

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2232 : epeakE 6055 2232 < (1 + (8 / 3) * (2 / 3) ^ 2232) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6055) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6055) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6055 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2231) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2232) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2233) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2232) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2232 {s : ℕ} (hs : 6055 ≤ s) :
    epeakE s 2232 < (1 + (8 / 3) * (2 / 3) ^ 2232) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2232

theorem dc_neg_of_ge_m2232 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2232)) / 16 + G / (64 * 3 ^ 2232))
        + epeakE s 2232)
    (hs : 6055 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2232

theorem threshold_m2233 : epeakE 6057 2233 < (1 + (8 / 3) * (2 / 3) ^ 2233) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6057) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6057) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6057 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2232) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2233) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2234) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2233) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2233 {s : ℕ} (hs : 6057 ≤ s) :
    epeakE s 2233 < (1 + (8 / 3) * (2 / 3) ^ 2233) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2233

theorem dc_neg_of_ge_m2233 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2233)) / 16 + G / (64 * 3 ^ 2233))
        + epeakE s 2233)
    (hs : 6057 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2233

theorem threshold_m2234 : epeakE 6060 2234 < (1 + (8 / 3) * (2 / 3) ^ 2234) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6060) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6060) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6060 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2233) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2234) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2235) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2234) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2234 {s : ℕ} (hs : 6060 ≤ s) :
    epeakE s 2234 < (1 + (8 / 3) * (2 / 3) ^ 2234) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2234

theorem dc_neg_of_ge_m2234 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2234)) / 16 + G / (64 * 3 ^ 2234))
        + epeakE s 2234)
    (hs : 6060 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2234

theorem threshold_m2235 : epeakE 6063 2235 < (1 + (8 / 3) * (2 / 3) ^ 2235) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6063) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6063) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6063 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2234) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2235) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2236) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2235) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2235 {s : ℕ} (hs : 6063 ≤ s) :
    epeakE s 2235 < (1 + (8 / 3) * (2 / 3) ^ 2235) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2235

theorem dc_neg_of_ge_m2235 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2235)) / 16 + G / (64 * 3 ^ 2235))
        + epeakE s 2235)
    (hs : 6063 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2235

theorem threshold_m2236 : epeakE 6065 2236 < (1 + (8 / 3) * (2 / 3) ^ 2236) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6065) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6065) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6065 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2235) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2236) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2237) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2236) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2236 {s : ℕ} (hs : 6065 ≤ s) :
    epeakE s 2236 < (1 + (8 / 3) * (2 / 3) ^ 2236) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2236

theorem dc_neg_of_ge_m2236 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2236)) / 16 + G / (64 * 3 ^ 2236))
        + epeakE s 2236)
    (hs : 6065 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2236

theorem threshold_m2237 : epeakE 6068 2237 < (1 + (8 / 3) * (2 / 3) ^ 2237) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6068) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6068) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6068 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2236) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2237) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2238) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2237) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2237 {s : ℕ} (hs : 6068 ≤ s) :
    epeakE s 2237 < (1 + (8 / 3) * (2 / 3) ^ 2237) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2237

theorem dc_neg_of_ge_m2237 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2237)) / 16 + G / (64 * 3 ^ 2237))
        + epeakE s 2237)
    (hs : 6068 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2237

theorem threshold_m2238 : epeakE 6071 2238 < (1 + (8 / 3) * (2 / 3) ^ 2238) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6071) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6071) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6071 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2237) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2238) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2239) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2238) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2238 {s : ℕ} (hs : 6071 ≤ s) :
    epeakE s 2238 < (1 + (8 / 3) * (2 / 3) ^ 2238) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2238

theorem dc_neg_of_ge_m2238 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2238)) / 16 + G / (64 * 3 ^ 2238))
        + epeakE s 2238)
    (hs : 6071 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2238

theorem threshold_m2239 : epeakE 6073 2239 < (1 + (8 / 3) * (2 / 3) ^ 2239) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6073) = ((108 / 125 : ℝ) ^ 128) ^ 47 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6073) = ((2 / 3 : ℝ) ^ 128) ^ 47 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6073 + 2)) = ((2 : ℝ) ^ 128) ^ 47 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2238) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2239) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2240) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2239) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2239 {s : ℕ} (hs : 6073 ≤ s) :
    epeakE s 2239 < (1 + (8 / 3) * (2 / 3) ^ 2239) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2239

theorem dc_neg_of_ge_m2239 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2239)) / 16 + G / (64 * 3 ^ 2239))
        + epeakE s 2239)
    (hs : 6073 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2239

end CollatzConjecture.EPeakDcThresholdsExt279
