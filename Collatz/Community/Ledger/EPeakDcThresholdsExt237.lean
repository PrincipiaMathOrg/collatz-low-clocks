import Collatz.Community.Ledger.EPeakDcThresholdsExt220

-- [lean-e] dc sign thresholds m=1896..1903 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt220; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt237

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1896 : epeakE 5144 1896 < (1 + (8 / 3) * (2 / 3) ^ 1896) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5144) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5144) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5146) = (((2 : ℝ)) ^ 128) ^ 40 * ((2 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1895) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1896) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1897) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1896) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1896 {s : ℕ} (hs : 5144 ≤ s) :
    epeakE s 1896 < (1 + (8 / 3) * (2 / 3) ^ 1896) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1896

theorem dc_neg_of_ge_m1896 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1896)) / 16 + G / (64 * 3 ^ 1896))
        + epeakE s 1896)
    (hs : 5144 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1896

theorem threshold_m1897 : epeakE 5147 1897 < (1 + (8 / 3) * (2 / 3) ^ 1897) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5147) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5147) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5149) = (((2 : ℝ)) ^ 128) ^ 40 * ((2 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1896) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1897) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1898) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1897) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1897 {s : ℕ} (hs : 5147 ≤ s) :
    epeakE s 1897 < (1 + (8 / 3) * (2 / 3) ^ 1897) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1897

theorem dc_neg_of_ge_m1897 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1897)) / 16 + G / (64 * 3 ^ 1897))
        + epeakE s 1897)
    (hs : 5147 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1897

theorem threshold_m1898 : epeakE 5150 1898 < (1 + (8 / 3) * (2 / 3) ^ 1898) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5150) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5150) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5152) = (((2 : ℝ)) ^ 128) ^ 40 * ((2 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1897) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1898) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1899) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1898) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1898 {s : ℕ} (hs : 5150 ≤ s) :
    epeakE s 1898 < (1 + (8 / 3) * (2 / 3) ^ 1898) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1898

theorem dc_neg_of_ge_m1898 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1898)) / 16 + G / (64 * 3 ^ 1898))
        + epeakE s 1898)
    (hs : 5150 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1898

theorem threshold_m1899 : epeakE 5152 1899 < (1 + (8 / 3) * (2 / 3) ^ 1899) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5152) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5152) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5154) = (((2 : ℝ)) ^ 128) ^ 40 * ((2 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1898) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1899) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1900) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1899) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1899 {s : ℕ} (hs : 5152 ≤ s) :
    epeakE s 1899 < (1 + (8 / 3) * (2 / 3) ^ 1899) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1899

theorem dc_neg_of_ge_m1899 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1899)) / 16 + G / (64 * 3 ^ 1899))
        + epeakE s 1899)
    (hs : 5152 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1899

theorem threshold_m1900 : epeakE 5155 1900 < (1 + (8 / 3) * (2 / 3) ^ 1900) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5155) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5155) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5157) = (((2 : ℝ)) ^ 128) ^ 40 * ((2 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1899) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1900) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1901) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1900) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1900 {s : ℕ} (hs : 5155 ≤ s) :
    epeakE s 1900 < (1 + (8 / 3) * (2 / 3) ^ 1900) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1900

theorem dc_neg_of_ge_m1900 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1900)) / 16 + G / (64 * 3 ^ 1900))
        + epeakE s 1900)
    (hs : 5155 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1900

theorem threshold_m1901 : epeakE 5158 1901 < (1 + (8 / 3) * (2 / 3) ^ 1901) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5158) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5158) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5160) = (((2 : ℝ)) ^ 128) ^ 40 * ((2 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1900) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1901) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1902) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1901) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1901 {s : ℕ} (hs : 5158 ≤ s) :
    epeakE s 1901 < (1 + (8 / 3) * (2 / 3) ^ 1901) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1901

theorem dc_neg_of_ge_m1901 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1901)) / 16 + G / (64 * 3 ^ 1901))
        + epeakE s 1901)
    (hs : 5158 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1901

theorem threshold_m1902 : epeakE 5160 1902 < (1 + (8 / 3) * (2 / 3) ^ 1902) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5160) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5160) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5162) = (((2 : ℝ)) ^ 128) ^ 40 * ((2 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1901) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1902) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1903) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1902) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1902 {s : ℕ} (hs : 5160 ≤ s) :
    epeakE s 1902 < (1 + (8 / 3) * (2 / 3) ^ 1902) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1902

theorem dc_neg_of_ge_m1902 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1902)) / 16 + G / (64 * 3 ^ 1902))
        + epeakE s 1902)
    (hs : 5160 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1902

theorem threshold_m1903 : epeakE 5163 1903 < (1 + (8 / 3) * (2 / 3) ^ 1903) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5163) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5163) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5165) = (((2 : ℝ)) ^ 128) ^ 40 * ((2 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1902) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1903) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1904) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1903) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1903 {s : ℕ} (hs : 5163 ≤ s) :
    epeakE s 1903 < (1 + (8 / 3) * (2 / 3) ^ 1903) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1903

theorem dc_neg_of_ge_m1903 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1903)) / 16 + G / (64 * 3 ^ 1903))
        + epeakE s 1903)
    (hs : 5163 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1903

end CollatzConjecture.EPeakDcThresholdsExt237
