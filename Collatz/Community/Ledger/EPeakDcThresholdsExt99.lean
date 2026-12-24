import Collatz.Community.Ledger.EPeakDcThresholdsExt96

/- [lean-e] dc sign thresholds m=792..799 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext97/Ext98 held unlanded, imports landed Ext96 instead (precedent; statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt99

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m792 : epeakE 2153 792 < (1 + (8 / 3) * (2 / 3) ^ 792) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2153) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2153) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2153 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 791) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 792) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 793) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 792) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m792 {s : ℕ} (hs : 2153 ≤ s) :
    epeakE s 792 < (1 + (8 / 3) * (2 / 3) ^ 792) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m792

theorem dc_neg_of_ge_m792 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 792)) / 16 + G / (64 * 3 ^ 792))
        + epeakE s 792)
    (hs : 2153 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m792

theorem threshold_m793 : epeakE 2156 793 < (1 + (8 / 3) * (2 / 3) ^ 793) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2156) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2156) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2156 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 792) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 793) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 794) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 793) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m793 {s : ℕ} (hs : 2156 ≤ s) :
    epeakE s 793 < (1 + (8 / 3) * (2 / 3) ^ 793) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m793

theorem dc_neg_of_ge_m793 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 793)) / 16 + G / (64 * 3 ^ 793))
        + epeakE s 793)
    (hs : 2156 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m793

theorem threshold_m794 : epeakE 2158 794 < (1 + (8 / 3) * (2 / 3) ^ 794) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2158) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2158) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2158 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 793) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 794) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 795) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 794) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m794 {s : ℕ} (hs : 2158 ≤ s) :
    epeakE s 794 < (1 + (8 / 3) * (2 / 3) ^ 794) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m794

theorem dc_neg_of_ge_m794 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 794)) / 16 + G / (64 * 3 ^ 794))
        + epeakE s 794)
    (hs : 2158 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m794

theorem threshold_m795 : epeakE 2161 795 < (1 + (8 / 3) * (2 / 3) ^ 795) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2161) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2161) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2161 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 794) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 795) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 796) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 795) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m795 {s : ℕ} (hs : 2161 ≤ s) :
    epeakE s 795 < (1 + (8 / 3) * (2 / 3) ^ 795) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m795

theorem dc_neg_of_ge_m795 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 795)) / 16 + G / (64 * 3 ^ 795))
        + epeakE s 795)
    (hs : 2161 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m795

theorem threshold_m796 : epeakE 2164 796 < (1 + (8 / 3) * (2 / 3) ^ 796) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2164) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2164) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2164 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 795) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 796) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 797) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 796) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m796 {s : ℕ} (hs : 2164 ≤ s) :
    epeakE s 796 < (1 + (8 / 3) * (2 / 3) ^ 796) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m796

theorem dc_neg_of_ge_m796 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 796)) / 16 + G / (64 * 3 ^ 796))
        + epeakE s 796)
    (hs : 2164 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m796

theorem threshold_m797 : epeakE 2166 797 < (1 + (8 / 3) * (2 / 3) ^ 797) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2166) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2166) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2166 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 796) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 797) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 798) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 797) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m797 {s : ℕ} (hs : 2166 ≤ s) :
    epeakE s 797 < (1 + (8 / 3) * (2 / 3) ^ 797) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m797

theorem dc_neg_of_ge_m797 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 797)) / 16 + G / (64 * 3 ^ 797))
        + epeakE s 797)
    (hs : 2166 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m797

theorem threshold_m798 : epeakE 2169 798 < (1 + (8 / 3) * (2 / 3) ^ 798) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2169) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2169) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2169 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 797) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 798) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 799) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 798) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m798 {s : ℕ} (hs : 2169 ≤ s) :
    epeakE s 798 < (1 + (8 / 3) * (2 / 3) ^ 798) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m798

theorem dc_neg_of_ge_m798 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 798)) / 16 + G / (64 * 3 ^ 798))
        + epeakE s 798)
    (hs : 2169 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m798

theorem threshold_m799 : epeakE 2172 799 < (1 + (8 / 3) * (2 / 3) ^ 799) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2172) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2172) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2172 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 798) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 799) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 800) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 799) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m799 {s : ℕ} (hs : 2172 ≤ s) :
    epeakE s 799 < (1 + (8 / 3) * (2 / 3) ^ 799) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m799

theorem dc_neg_of_ge_m799 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 799)) / 16 + G / (64 * 3 ^ 799))
        + epeakE s 799)
    (hs : 2172 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m799

end CollatzConjecture.EPeakDcThresholdsExt99
