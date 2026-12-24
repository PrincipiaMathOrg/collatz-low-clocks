import Collatz.Community.Ledger.EPeakDcThresholdsExt253

-- [lean-e] dc sign thresholds m=2112..2119 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt253; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt264

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2112 : epeakE 5729 2112 < (1 + (8 / 3) * (2 / 3) ^ 2112) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5729) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5729) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5731) = (((2 : ℝ)) ^ 128) ^ 44 * ((2 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2111) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2112) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2113) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2112) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2112 {s : ℕ} (hs : 5729 ≤ s) :
    epeakE s 2112 < (1 + (8 / 3) * (2 / 3) ^ 2112) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2112

theorem dc_neg_of_ge_m2112 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2112)) / 16 + G / (64 * 3 ^ 2112))
        + epeakE s 2112)
    (hs : 5729 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2112

theorem threshold_m2113 : epeakE 5732 2113 < (1 + (8 / 3) * (2 / 3) ^ 2113) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5732) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5732) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5734) = (((2 : ℝ)) ^ 128) ^ 44 * ((2 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2112) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2113) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2114) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2113) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2113 {s : ℕ} (hs : 5732 ≤ s) :
    epeakE s 2113 < (1 + (8 / 3) * (2 / 3) ^ 2113) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2113

theorem dc_neg_of_ge_m2113 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2113)) / 16 + G / (64 * 3 ^ 2113))
        + epeakE s 2113)
    (hs : 5732 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2113

theorem threshold_m2114 : epeakE 5735 2114 < (1 + (8 / 3) * (2 / 3) ^ 2114) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5735) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5735) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5737) = (((2 : ℝ)) ^ 128) ^ 44 * ((2 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2113) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2114) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2115) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2114) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2114 {s : ℕ} (hs : 5735 ≤ s) :
    epeakE s 2114 < (1 + (8 / 3) * (2 / 3) ^ 2114) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2114

theorem dc_neg_of_ge_m2114 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2114)) / 16 + G / (64 * 3 ^ 2114))
        + epeakE s 2114)
    (hs : 5735 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2114

theorem threshold_m2115 : epeakE 5738 2115 < (1 + (8 / 3) * (2 / 3) ^ 2115) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5738) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5738) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5740) = (((2 : ℝ)) ^ 128) ^ 44 * ((2 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2114) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2115) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2116) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2115) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2115 {s : ℕ} (hs : 5738 ≤ s) :
    epeakE s 2115 < (1 + (8 / 3) * (2 / 3) ^ 2115) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2115

theorem dc_neg_of_ge_m2115 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2115)) / 16 + G / (64 * 3 ^ 2115))
        + epeakE s 2115)
    (hs : 5738 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2115

theorem threshold_m2116 : epeakE 5740 2116 < (1 + (8 / 3) * (2 / 3) ^ 2116) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5740) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5740) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5742) = (((2 : ℝ)) ^ 128) ^ 44 * ((2 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2115) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2116) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2117) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2116) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2116 {s : ℕ} (hs : 5740 ≤ s) :
    epeakE s 2116 < (1 + (8 / 3) * (2 / 3) ^ 2116) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2116

theorem dc_neg_of_ge_m2116 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2116)) / 16 + G / (64 * 3 ^ 2116))
        + epeakE s 2116)
    (hs : 5740 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2116

theorem threshold_m2117 : epeakE 5743 2117 < (1 + (8 / 3) * (2 / 3) ^ 2117) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5743) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5743) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5745) = (((2 : ℝ)) ^ 128) ^ 44 * ((2 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2116) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2117) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2118) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2117) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2117 {s : ℕ} (hs : 5743 ≤ s) :
    epeakE s 2117 < (1 + (8 / 3) * (2 / 3) ^ 2117) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2117

theorem dc_neg_of_ge_m2117 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2117)) / 16 + G / (64 * 3 ^ 2117))
        + epeakE s 2117)
    (hs : 5743 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2117

theorem threshold_m2118 : epeakE 5746 2118 < (1 + (8 / 3) * (2 / 3) ^ 2118) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5746) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5746) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5748) = (((2 : ℝ)) ^ 128) ^ 44 * ((2 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2117) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2118) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2119) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2118) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2118 {s : ℕ} (hs : 5746 ≤ s) :
    epeakE s 2118 < (1 + (8 / 3) * (2 / 3) ^ 2118) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2118

theorem dc_neg_of_ge_m2118 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2118)) / 16 + G / (64 * 3 ^ 2118))
        + epeakE s 2118)
    (hs : 5746 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2118

theorem threshold_m2119 : epeakE 5748 2119 < (1 + (8 / 3) * (2 / 3) ^ 2119) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5748) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5748) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5750) = (((2 : ℝ)) ^ 128) ^ 44 * ((2 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2118) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2119) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2120) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2119) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2119 {s : ℕ} (hs : 5748 ≤ s) :
    epeakE s 2119 < (1 + (8 / 3) * (2 / 3) ^ 2119) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2119

theorem dc_neg_of_ge_m2119 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2119)) / 16 + G / (64 * 3 ^ 2119))
        + epeakE s 2119)
    (hs : 5748 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2119

end CollatzConjecture.EPeakDcThresholdsExt264
