import Collatz.Community.Ledger.EPeakDcThresholdsExt36

/- [lean-e] dc sign thresholds m=296..303 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext36; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt37

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m296 : epeakE 809 296 < (1 + (8 / 3) * (2 / 3) ^ 296) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 809) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 809) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (809 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 295) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 296) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 297) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 296) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m296 {s : ℕ} (hs : 809 ≤ s) :
    epeakE s 296 < (1 + (8 / 3) * (2 / 3) ^ 296) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m296

theorem dc_neg_of_ge_m296 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 296)) / 16 + G / (64 * 3 ^ 296))
        + epeakE s 296)
    (hs : 809 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m296

theorem threshold_m297 : epeakE 812 297 < (1 + (8 / 3) * (2 / 3) ^ 297) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 812) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 812) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (812 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 296) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 297) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 298) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 297) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m297 {s : ℕ} (hs : 812 ≤ s) :
    epeakE s 297 < (1 + (8 / 3) * (2 / 3) ^ 297) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m297

theorem dc_neg_of_ge_m297 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 297)) / 16 + G / (64 * 3 ^ 297))
        + epeakE s 297)
    (hs : 812 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m297

theorem threshold_m298 : epeakE 814 298 < (1 + (8 / 3) * (2 / 3) ^ 298) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 814) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 814) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (814 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 297) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 298) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 299) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 298) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m298 {s : ℕ} (hs : 814 ≤ s) :
    epeakE s 298 < (1 + (8 / 3) * (2 / 3) ^ 298) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m298

theorem dc_neg_of_ge_m298 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 298)) / 16 + G / (64 * 3 ^ 298))
        + epeakE s 298)
    (hs : 814 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m298

theorem threshold_m299 : epeakE 817 299 < (1 + (8 / 3) * (2 / 3) ^ 299) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 817) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 817) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (817 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 298) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 299) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 300) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 299) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m299 {s : ℕ} (hs : 817 ≤ s) :
    epeakE s 299 < (1 + (8 / 3) * (2 / 3) ^ 299) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m299

theorem dc_neg_of_ge_m299 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 299)) / 16 + G / (64 * 3 ^ 299))
        + epeakE s 299)
    (hs : 817 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m299

theorem threshold_m300 : epeakE 820 300 < (1 + (8 / 3) * (2 / 3) ^ 300) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 820) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 820) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (820 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 299) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 300) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 301) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 300) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m300 {s : ℕ} (hs : 820 ≤ s) :
    epeakE s 300 < (1 + (8 / 3) * (2 / 3) ^ 300) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m300

theorem dc_neg_of_ge_m300 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 300)) / 16 + G / (64 * 3 ^ 300))
        + epeakE s 300)
    (hs : 820 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m300

theorem threshold_m301 : epeakE 822 301 < (1 + (8 / 3) * (2 / 3) ^ 301) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 822) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 822) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (822 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 300) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 301) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 302) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 301) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m301 {s : ℕ} (hs : 822 ≤ s) :
    epeakE s 301 < (1 + (8 / 3) * (2 / 3) ^ 301) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m301

theorem dc_neg_of_ge_m301 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 301)) / 16 + G / (64 * 3 ^ 301))
        + epeakE s 301)
    (hs : 822 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m301

theorem threshold_m302 : epeakE 825 302 < (1 + (8 / 3) * (2 / 3) ^ 302) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 825) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 825) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (825 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 301) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 302) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 303) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 302) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m302 {s : ℕ} (hs : 825 ≤ s) :
    epeakE s 302 < (1 + (8 / 3) * (2 / 3) ^ 302) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m302

theorem dc_neg_of_ge_m302 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 302)) / 16 + G / (64 * 3 ^ 302))
        + epeakE s 302)
    (hs : 825 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m302

theorem threshold_m303 : epeakE 828 303 < (1 + (8 / 3) * (2 / 3) ^ 303) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 828) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 828) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (828 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 302) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 303) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 304) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 303) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m303 {s : ℕ} (hs : 828 ≤ s) :
    epeakE s 303 < (1 + (8 / 3) * (2 / 3) ^ 303) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m303

theorem dc_neg_of_ge_m303 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 303)) / 16 + G / (64 * 3 ^ 303))
        + epeakE s 303)
    (hs : 828 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m303

end CollatzConjecture.EPeakDcThresholdsExt37
