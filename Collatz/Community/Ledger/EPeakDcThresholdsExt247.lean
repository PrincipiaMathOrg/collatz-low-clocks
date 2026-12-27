import Collatz.Community.Ledger.EPeakDcThresholdsExt236

-- [lean-e] dc sign thresholds m=1976..1983 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt236; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt247

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1976 : epeakE 5361 1976 < (1 + (8 / 3) * (2 / 3) ^ 1976) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5361) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5361) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5361 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1975) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1976) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1977) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1976) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1976 {s : ℕ} (hs : 5361 ≤ s) :
    epeakE s 1976 < (1 + (8 / 3) * (2 / 3) ^ 1976) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1976

theorem dc_neg_of_ge_m1976 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1976)) / 16 + G / (64 * 3 ^ 1976))
        + epeakE s 1976)
    (hs : 5361 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1976


theorem threshold_m1977 : epeakE 5364 1977 < (1 + (8 / 3) * (2 / 3) ^ 1977) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5364) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5364) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5364 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1976) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1977) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1978) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1977) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1977 {s : ℕ} (hs : 5364 ≤ s) :
    epeakE s 1977 < (1 + (8 / 3) * (2 / 3) ^ 1977) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1977

theorem dc_neg_of_ge_m1977 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1977)) / 16 + G / (64 * 3 ^ 1977))
        + epeakE s 1977)
    (hs : 5364 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1977


theorem threshold_m1978 : epeakE 5366 1978 < (1 + (8 / 3) * (2 / 3) ^ 1978) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5366) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5366) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5366 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1977) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1978) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1979) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1978) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1978 {s : ℕ} (hs : 5366 ≤ s) :
    epeakE s 1978 < (1 + (8 / 3) * (2 / 3) ^ 1978) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1978

theorem dc_neg_of_ge_m1978 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1978)) / 16 + G / (64 * 3 ^ 1978))
        + epeakE s 1978)
    (hs : 5366 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1978


theorem threshold_m1979 : epeakE 5369 1979 < (1 + (8 / 3) * (2 / 3) ^ 1979) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5369) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5369) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5369 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1978) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1979) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1980) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1979) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1979 {s : ℕ} (hs : 5369 ≤ s) :
    epeakE s 1979 < (1 + (8 / 3) * (2 / 3) ^ 1979) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1979

theorem dc_neg_of_ge_m1979 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1979)) / 16 + G / (64 * 3 ^ 1979))
        + epeakE s 1979)
    (hs : 5369 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1979


theorem threshold_m1980 : epeakE 5372 1980 < (1 + (8 / 3) * (2 / 3) ^ 1980) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5372) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5372) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5372 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1979) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1980) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1981) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1980) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1980 {s : ℕ} (hs : 5372 ≤ s) :
    epeakE s 1980 < (1 + (8 / 3) * (2 / 3) ^ 1980) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1980

theorem dc_neg_of_ge_m1980 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1980)) / 16 + G / (64 * 3 ^ 1980))
        + epeakE s 1980)
    (hs : 5372 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1980


theorem threshold_m1981 : epeakE 5374 1981 < (1 + (8 / 3) * (2 / 3) ^ 1981) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5374) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5374) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5374 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1980) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1981) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1982) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1981) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1981 {s : ℕ} (hs : 5374 ≤ s) :
    epeakE s 1981 < (1 + (8 / 3) * (2 / 3) ^ 1981) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1981

theorem dc_neg_of_ge_m1981 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1981)) / 16 + G / (64 * 3 ^ 1981))
        + epeakE s 1981)
    (hs : 5374 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1981


theorem threshold_m1982 : epeakE 5377 1982 < (1 + (8 / 3) * (2 / 3) ^ 1982) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5377) = (((108 / 125 : ℝ)) ^ 128) ^ 42 * ((108 / 125 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5377) = (((2 / 3 : ℝ)) ^ 128) ^ 42 * ((2 / 3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5377 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1981) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1982) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1983) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1982) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1982 {s : ℕ} (hs : 5377 ≤ s) :
    epeakE s 1982 < (1 + (8 / 3) * (2 / 3) ^ 1982) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1982

theorem dc_neg_of_ge_m1982 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1982)) / 16 + G / (64 * 3 ^ 1982))
        + epeakE s 1982)
    (hs : 5377 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1982


theorem threshold_m1983 : epeakE 5380 1983 < (1 + (8 / 3) * (2 / 3) ^ 1983) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5380) = (((108 / 125 : ℝ)) ^ 128) ^ 42 * ((108 / 125 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5380) = (((2 / 3 : ℝ)) ^ 128) ^ 42 * ((2 / 3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5380 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1982) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1983) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1984) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1983) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1983 {s : ℕ} (hs : 5380 ≤ s) :
    epeakE s 1983 < (1 + (8 / 3) * (2 / 3) ^ 1983) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1983

theorem dc_neg_of_ge_m1983 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1983)) / 16 + G / (64 * 3 ^ 1983))
        + epeakE s 1983)
    (hs : 5380 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1983


end CollatzConjecture.EPeakDcThresholdsExt247
