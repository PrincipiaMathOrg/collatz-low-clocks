import Collatz.Community.Ledger.EPeakDcThresholdsExt48

/- [lean-e] dc sign thresholds m=400..407 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext48 (Ext49 held unlanded; precedent); proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt50

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m400 : epeakE 1091 400 < (1 + (8 / 3) * (2 / 3) ^ 400) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1091) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1091) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1091 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 399) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 400) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 401) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 400) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m400 {s : ℕ} (hs : 1091 ≤ s) :
    epeakE s 400 < (1 + (8 / 3) * (2 / 3) ^ 400) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m400

theorem dc_neg_of_ge_m400 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 400)) / 16 + G / (64 * 3 ^ 400))
        + epeakE s 400)
    (hs : 1091 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m400

theorem threshold_m401 : epeakE 1093 401 < (1 + (8 / 3) * (2 / 3) ^ 401) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1093) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1093) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1093 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 400) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 401) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 402) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 401) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m401 {s : ℕ} (hs : 1093 ≤ s) :
    epeakE s 401 < (1 + (8 / 3) * (2 / 3) ^ 401) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m401

theorem dc_neg_of_ge_m401 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 401)) / 16 + G / (64 * 3 ^ 401))
        + epeakE s 401)
    (hs : 1093 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m401

theorem threshold_m402 : epeakE 1096 402 < (1 + (8 / 3) * (2 / 3) ^ 402) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1096) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1096) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1096 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 401) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 402) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 403) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 402) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m402 {s : ℕ} (hs : 1096 ≤ s) :
    epeakE s 402 < (1 + (8 / 3) * (2 / 3) ^ 402) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m402

theorem dc_neg_of_ge_m402 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 402)) / 16 + G / (64 * 3 ^ 402))
        + epeakE s 402)
    (hs : 1096 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m402

theorem threshold_m403 : epeakE 1099 403 < (1 + (8 / 3) * (2 / 3) ^ 403) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1099) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1099) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1099 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 402) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 403) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 404) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 403) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m403 {s : ℕ} (hs : 1099 ≤ s) :
    epeakE s 403 < (1 + (8 / 3) * (2 / 3) ^ 403) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m403

theorem dc_neg_of_ge_m403 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 403)) / 16 + G / (64 * 3 ^ 403))
        + epeakE s 403)
    (hs : 1099 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m403

theorem threshold_m404 : epeakE 1102 404 < (1 + (8 / 3) * (2 / 3) ^ 404) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1102) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1102) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1102 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 403) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 404) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 405) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 404) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m404 {s : ℕ} (hs : 1102 ≤ s) :
    epeakE s 404 < (1 + (8 / 3) * (2 / 3) ^ 404) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m404

theorem dc_neg_of_ge_m404 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 404)) / 16 + G / (64 * 3 ^ 404))
        + epeakE s 404)
    (hs : 1102 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m404

theorem threshold_m405 : epeakE 1104 405 < (1 + (8 / 3) * (2 / 3) ^ 405) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1104) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1104) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1104 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 404) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 405) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 406) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 405) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m405 {s : ℕ} (hs : 1104 ≤ s) :
    epeakE s 405 < (1 + (8 / 3) * (2 / 3) ^ 405) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m405

theorem dc_neg_of_ge_m405 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 405)) / 16 + G / (64 * 3 ^ 405))
        + epeakE s 405)
    (hs : 1104 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m405

theorem threshold_m406 : epeakE 1107 406 < (1 + (8 / 3) * (2 / 3) ^ 406) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1107) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1107) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1107 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 405) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 406) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 407) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 406) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m406 {s : ℕ} (hs : 1107 ≤ s) :
    epeakE s 406 < (1 + (8 / 3) * (2 / 3) ^ 406) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m406

theorem dc_neg_of_ge_m406 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 406)) / 16 + G / (64 * 3 ^ 406))
        + epeakE s 406)
    (hs : 1107 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m406

theorem threshold_m407 : epeakE 1110 407 < (1 + (8 / 3) * (2 / 3) ^ 407) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1110) = ((108 / 125 : ℝ) ^ 128) ^ 8 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1110) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1110 + 2)) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 406) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 407) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 408) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 407) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m407 {s : ℕ} (hs : 1110 ≤ s) :
    epeakE s 407 < (1 + (8 / 3) * (2 / 3) ^ 407) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m407

theorem dc_neg_of_ge_m407 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 407)) / 16 + G / (64 * 3 ^ 407))
        + epeakE s 407)
    (hs : 1110 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m407

end CollatzConjecture.EPeakDcThresholdsExt50
