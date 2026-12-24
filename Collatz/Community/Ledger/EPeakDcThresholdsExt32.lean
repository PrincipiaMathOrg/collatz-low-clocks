import Collatz.Community.Ledger.EPeakDcThresholdsExt31

/- [lean-e] dc sign thresholds m=256..263 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext31; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt32

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m256 : epeakE 701 256 < (1 + (8 / 3) * (2 / 3) ^ 256) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 701) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 701) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (701 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 255) = ((2 : ℝ) ^ 128) ^ 1 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 256) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 257) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 256) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m256 {s : ℕ} (hs : 701 ≤ s) :
    epeakE s 256 < (1 + (8 / 3) * (2 / 3) ^ 256) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m256

theorem dc_neg_of_ge_m256 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 256)) / 16 + G / (64 * 3 ^ 256))
        + epeakE s 256)
    (hs : 701 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m256

theorem threshold_m257 : epeakE 703 257 < (1 + (8 / 3) * (2 / 3) ^ 257) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 703) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 703) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (703 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 256) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 257) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 258) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 257) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m257 {s : ℕ} (hs : 703 ≤ s) :
    epeakE s 257 < (1 + (8 / 3) * (2 / 3) ^ 257) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m257

theorem dc_neg_of_ge_m257 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 257)) / 16 + G / (64 * 3 ^ 257))
        + epeakE s 257)
    (hs : 703 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m257

theorem threshold_m258 : epeakE 706 258 < (1 + (8 / 3) * (2 / 3) ^ 258) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 706) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 706) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (706 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 257) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 258) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 259) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 258) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m258 {s : ℕ} (hs : 706 ≤ s) :
    epeakE s 258 < (1 + (8 / 3) * (2 / 3) ^ 258) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m258

theorem dc_neg_of_ge_m258 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 258)) / 16 + G / (64 * 3 ^ 258))
        + epeakE s 258)
    (hs : 706 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m258

theorem threshold_m259 : epeakE 709 259 < (1 + (8 / 3) * (2 / 3) ^ 259) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 709) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 709) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (709 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 258) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 259) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 260) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 259) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m259 {s : ℕ} (hs : 709 ≤ s) :
    epeakE s 259 < (1 + (8 / 3) * (2 / 3) ^ 259) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m259

theorem dc_neg_of_ge_m259 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 259)) / 16 + G / (64 * 3 ^ 259))
        + epeakE s 259)
    (hs : 709 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m259

theorem threshold_m260 : epeakE 711 260 < (1 + (8 / 3) * (2 / 3) ^ 260) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 711) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 711) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (711 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 259) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 260) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 261) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 260) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m260 {s : ℕ} (hs : 711 ≤ s) :
    epeakE s 260 < (1 + (8 / 3) * (2 / 3) ^ 260) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m260

theorem dc_neg_of_ge_m260 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 260)) / 16 + G / (64 * 3 ^ 260))
        + epeakE s 260)
    (hs : 711 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m260

theorem threshold_m261 : epeakE 714 261 < (1 + (8 / 3) * (2 / 3) ^ 261) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 714) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 714) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (714 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 260) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 261) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 262) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 261) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m261 {s : ℕ} (hs : 714 ≤ s) :
    epeakE s 261 < (1 + (8 / 3) * (2 / 3) ^ 261) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m261

theorem dc_neg_of_ge_m261 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 261)) / 16 + G / (64 * 3 ^ 261))
        + epeakE s 261)
    (hs : 714 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m261

theorem threshold_m262 : epeakE 717 262 < (1 + (8 / 3) * (2 / 3) ^ 262) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 717) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 717) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (717 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 261) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 262) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 263) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 262) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m262 {s : ℕ} (hs : 717 ≤ s) :
    epeakE s 262 < (1 + (8 / 3) * (2 / 3) ^ 262) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m262

theorem dc_neg_of_ge_m262 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 262)) / 16 + G / (64 * 3 ^ 262))
        + epeakE s 262)
    (hs : 717 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m262

theorem threshold_m263 : epeakE 719 263 < (1 + (8 / 3) * (2 / 3) ^ 263) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 719) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 719) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (719 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 262) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 263) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 264) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 263) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m263 {s : ℕ} (hs : 719 ≤ s) :
    epeakE s 263 < (1 + (8 / 3) * (2 / 3) ^ 263) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m263

theorem dc_neg_of_ge_m263 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 263)) / 16 + G / (64 * 3 ^ 263))
        + epeakE s 263)
    (hs : 719 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m263

end CollatzConjecture.EPeakDcThresholdsExt32
