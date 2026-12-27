import Collatz.Community.Ledger.EPeakDcThresholdsExt296

/- [lean-e] dc sign thresholds m=2424..2431 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext297-302 held/unlanded at claim time, imports landed Ext296 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt303

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2424 : epeakE 6575 2424 < (1 + (8 / 3) * (2 / 3) ^ 2424) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6575) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6575) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6575 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2423) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2424) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2425) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2424) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2424 {s : ℕ} (hs : 6575 ≤ s) :
    epeakE s 2424 < (1 + (8 / 3) * (2 / 3) ^ 2424) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2424

theorem dc_neg_of_ge_m2424 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2424)) / 16 + G / (64 * 3 ^ 2424))
        + epeakE s 2424)
    (hs : 6575 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2424

theorem threshold_m2425 : epeakE 6577 2425 < (1 + (8 / 3) * (2 / 3) ^ 2425) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6577) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6577) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6577 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2424) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2425) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2426) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2425) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2425 {s : ℕ} (hs : 6577 ≤ s) :
    epeakE s 2425 < (1 + (8 / 3) * (2 / 3) ^ 2425) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2425

theorem dc_neg_of_ge_m2425 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2425)) / 16 + G / (64 * 3 ^ 2425))
        + epeakE s 2425)
    (hs : 6577 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2425

theorem threshold_m2426 : epeakE 6580 2426 < (1 + (8 / 3) * (2 / 3) ^ 2426) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6580) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6580) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6580 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2425) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2426) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2427) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2426) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2426 {s : ℕ} (hs : 6580 ≤ s) :
    epeakE s 2426 < (1 + (8 / 3) * (2 / 3) ^ 2426) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2426

theorem dc_neg_of_ge_m2426 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2426)) / 16 + G / (64 * 3 ^ 2426))
        + epeakE s 2426)
    (hs : 6580 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2426

theorem threshold_m2427 : epeakE 6583 2427 < (1 + (8 / 3) * (2 / 3) ^ 2427) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6583) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6583) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6583 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2426) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2427) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2428) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2427) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2427 {s : ℕ} (hs : 6583 ≤ s) :
    epeakE s 2427 < (1 + (8 / 3) * (2 / 3) ^ 2427) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2427

theorem dc_neg_of_ge_m2427 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2427)) / 16 + G / (64 * 3 ^ 2427))
        + epeakE s 2427)
    (hs : 6583 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2427

theorem threshold_m2428 : epeakE 6586 2428 < (1 + (8 / 3) * (2 / 3) ^ 2428) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6586) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6586) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6586 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2427) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2428) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2429) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2428) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2428 {s : ℕ} (hs : 6586 ≤ s) :
    epeakE s 2428 < (1 + (8 / 3) * (2 / 3) ^ 2428) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2428

theorem dc_neg_of_ge_m2428 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2428)) / 16 + G / (64 * 3 ^ 2428))
        + epeakE s 2428)
    (hs : 6586 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2428

theorem threshold_m2429 : epeakE 6588 2429 < (1 + (8 / 3) * (2 / 3) ^ 2429) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6588) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6588) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6588 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2428) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2429) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2430) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2429) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2429 {s : ℕ} (hs : 6588 ≤ s) :
    epeakE s 2429 < (1 + (8 / 3) * (2 / 3) ^ 2429) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2429

theorem dc_neg_of_ge_m2429 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2429)) / 16 + G / (64 * 3 ^ 2429))
        + epeakE s 2429)
    (hs : 6588 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2429

theorem threshold_m2430 : epeakE 6591 2430 < (1 + (8 / 3) * (2 / 3) ^ 2430) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6591) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6591) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6591 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2429) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2430) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2431) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2430) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2430 {s : ℕ} (hs : 6591 ≤ s) :
    epeakE s 2430 < (1 + (8 / 3) * (2 / 3) ^ 2430) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2430

theorem dc_neg_of_ge_m2430 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2430)) / 16 + G / (64 * 3 ^ 2430))
        + epeakE s 2430)
    (hs : 6591 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2430

theorem threshold_m2431 : epeakE 6594 2431 < (1 + (8 / 3) * (2 / 3) ^ 2431) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6594) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6594) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6594 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2430) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2431) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2432) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2431) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2431 {s : ℕ} (hs : 6594 ≤ s) :
    epeakE s 2431 < (1 + (8 / 3) * (2 / 3) ^ 2431) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2431

theorem dc_neg_of_ge_m2431 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2431)) / 16 + G / (64 * 3 ^ 2431))
        + epeakE s 2431)
    (hs : 6594 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2431

end CollatzConjecture.EPeakDcThresholdsExt303
