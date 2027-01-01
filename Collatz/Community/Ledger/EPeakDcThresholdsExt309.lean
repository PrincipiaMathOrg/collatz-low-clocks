import Collatz.Community.Ledger.EPeakDcThresholdsExt303

/- [lean-e] dc sign thresholds m=2472..2479 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext304-308 held/unlanded at claim time, imports landed Ext303 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt309

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2472 : epeakE 6705 2472 < (1 + (8 / 3) * (2 / 3) ^ 2472) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6705) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6705) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6705 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2471) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2472) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2473) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2472) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2472 {s : ℕ} (hs : 6705 ≤ s) :
    epeakE s 2472 < (1 + (8 / 3) * (2 / 3) ^ 2472) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2472

theorem dc_neg_of_ge_m2472 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2472)) / 16 + G / (64 * 3 ^ 2472))
        + epeakE s 2472)
    (hs : 6705 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2472

theorem threshold_m2473 : epeakE 6708 2473 < (1 + (8 / 3) * (2 / 3) ^ 2473) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6708) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6708) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6708 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2472) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2473) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2474) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2473) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2473 {s : ℕ} (hs : 6708 ≤ s) :
    epeakE s 2473 < (1 + (8 / 3) * (2 / 3) ^ 2473) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2473

theorem dc_neg_of_ge_m2473 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2473)) / 16 + G / (64 * 3 ^ 2473))
        + epeakE s 2473)
    (hs : 6708 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2473

theorem threshold_m2474 : epeakE 6710 2474 < (1 + (8 / 3) * (2 / 3) ^ 2474) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6710) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6710) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6710 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2473) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2474) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2475) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2474) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2474 {s : ℕ} (hs : 6710 ≤ s) :
    epeakE s 2474 < (1 + (8 / 3) * (2 / 3) ^ 2474) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2474

theorem dc_neg_of_ge_m2474 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2474)) / 16 + G / (64 * 3 ^ 2474))
        + epeakE s 2474)
    (hs : 6710 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2474

theorem threshold_m2475 : epeakE 6713 2475 < (1 + (8 / 3) * (2 / 3) ^ 2475) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6713) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6713) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6713 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2474) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2475) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2476) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2475) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2475 {s : ℕ} (hs : 6713 ≤ s) :
    epeakE s 2475 < (1 + (8 / 3) * (2 / 3) ^ 2475) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2475

theorem dc_neg_of_ge_m2475 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2475)) / 16 + G / (64 * 3 ^ 2475))
        + epeakE s 2475)
    (hs : 6713 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2475

theorem threshold_m2476 : epeakE 6716 2476 < (1 + (8 / 3) * (2 / 3) ^ 2476) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6716) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6716) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6716 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2475) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2476) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2477) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2476) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2476 {s : ℕ} (hs : 6716 ≤ s) :
    epeakE s 2476 < (1 + (8 / 3) * (2 / 3) ^ 2476) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2476

theorem dc_neg_of_ge_m2476 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2476)) / 16 + G / (64 * 3 ^ 2476))
        + epeakE s 2476)
    (hs : 6716 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2476

theorem threshold_m2477 : epeakE 6718 2477 < (1 + (8 / 3) * (2 / 3) ^ 2477) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6718) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6718) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6718 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2476) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2477) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2478) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2477) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2477 {s : ℕ} (hs : 6718 ≤ s) :
    epeakE s 2477 < (1 + (8 / 3) * (2 / 3) ^ 2477) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2477

theorem dc_neg_of_ge_m2477 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2477)) / 16 + G / (64 * 3 ^ 2477))
        + epeakE s 2477)
    (hs : 6718 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2477

theorem threshold_m2478 : epeakE 6721 2478 < (1 + (8 / 3) * (2 / 3) ^ 2478) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6721) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6721) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6721 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2477) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2478) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2479) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2478) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2478 {s : ℕ} (hs : 6721 ≤ s) :
    epeakE s 2478 < (1 + (8 / 3) * (2 / 3) ^ 2478) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2478

theorem dc_neg_of_ge_m2478 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2478)) / 16 + G / (64 * 3 ^ 2478))
        + epeakE s 2478)
    (hs : 6721 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2478

theorem threshold_m2479 : epeakE 6724 2479 < (1 + (8 / 3) * (2 / 3) ^ 2479) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6724) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6724) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6724 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2478) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2479) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2480) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2479) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2479 {s : ℕ} (hs : 6724 ≤ s) :
    epeakE s 2479 < (1 + (8 / 3) * (2 / 3) ^ 2479) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2479

theorem dc_neg_of_ge_m2479 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2479)) / 16 + G / (64 * 3 ^ 2479))
        + epeakE s 2479)
    (hs : 6724 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2479

end CollatzConjecture.EPeakDcThresholdsExt309
