import Collatz.Community.Ledger.EPeakDcThresholdsExt95

/- [lean-e] dc sign thresholds m=768..775 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Imports landed Ext95 as specified.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt96

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m768 : epeakE 2088 768 < (1 + (8 / 3) * (2 / 3) ^ 768) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2088) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2088) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2088 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 767) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 768) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 769) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 768) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m768 {s : ℕ} (hs : 2088 ≤ s) :
    epeakE s 768 < (1 + (8 / 3) * (2 / 3) ^ 768) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m768

theorem dc_neg_of_ge_m768 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 768)) / 16 + G / (64 * 3 ^ 768))
        + epeakE s 768)
    (hs : 2088 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m768

theorem threshold_m769 : epeakE 2091 769 < (1 + (8 / 3) * (2 / 3) ^ 769) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2091) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2091) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2091 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 768) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 769) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 770) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 769) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m769 {s : ℕ} (hs : 2091 ≤ s) :
    epeakE s 769 < (1 + (8 / 3) * (2 / 3) ^ 769) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m769

theorem dc_neg_of_ge_m769 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 769)) / 16 + G / (64 * 3 ^ 769))
        + epeakE s 769)
    (hs : 2091 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m769

theorem threshold_m770 : epeakE 2093 770 < (1 + (8 / 3) * (2 / 3) ^ 770) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2093) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2093) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2093 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 769) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 770) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 771) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 770) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m770 {s : ℕ} (hs : 2093 ≤ s) :
    epeakE s 770 < (1 + (8 / 3) * (2 / 3) ^ 770) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m770

theorem dc_neg_of_ge_m770 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 770)) / 16 + G / (64 * 3 ^ 770))
        + epeakE s 770)
    (hs : 2093 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m770

theorem threshold_m771 : epeakE 2096 771 < (1 + (8 / 3) * (2 / 3) ^ 771) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2096) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2096) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2096 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 770) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 771) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 772) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 771) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m771 {s : ℕ} (hs : 2096 ≤ s) :
    epeakE s 771 < (1 + (8 / 3) * (2 / 3) ^ 771) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m771

theorem dc_neg_of_ge_m771 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 771)) / 16 + G / (64 * 3 ^ 771))
        + epeakE s 771)
    (hs : 2096 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m771

theorem threshold_m772 : epeakE 2099 772 < (1 + (8 / 3) * (2 / 3) ^ 772) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2099) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2099) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2099 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 771) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 772) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 773) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 772) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m772 {s : ℕ} (hs : 2099 ≤ s) :
    epeakE s 772 < (1 + (8 / 3) * (2 / 3) ^ 772) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m772

theorem dc_neg_of_ge_m772 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 772)) / 16 + G / (64 * 3 ^ 772))
        + epeakE s 772)
    (hs : 2099 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m772

theorem threshold_m773 : epeakE 2101 773 < (1 + (8 / 3) * (2 / 3) ^ 773) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2101) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2101) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2101 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 772) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 773) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 774) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 773) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m773 {s : ℕ} (hs : 2101 ≤ s) :
    epeakE s 773 < (1 + (8 / 3) * (2 / 3) ^ 773) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m773

theorem dc_neg_of_ge_m773 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 773)) / 16 + G / (64 * 3 ^ 773))
        + epeakE s 773)
    (hs : 2101 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m773

theorem threshold_m774 : epeakE 2104 774 < (1 + (8 / 3) * (2 / 3) ^ 774) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2104) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2104) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2104 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 773) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 774) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 775) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 774) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m774 {s : ℕ} (hs : 2104 ≤ s) :
    epeakE s 774 < (1 + (8 / 3) * (2 / 3) ^ 774) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m774

theorem dc_neg_of_ge_m774 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 774)) / 16 + G / (64 * 3 ^ 774))
        + epeakE s 774)
    (hs : 2104 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m774

theorem threshold_m775 : epeakE 2107 775 < (1 + (8 / 3) * (2 / 3) ^ 775) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2107) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2107) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2107 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 774) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 775) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 776) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 775) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m775 {s : ℕ} (hs : 2107 ≤ s) :
    epeakE s 775 < (1 + (8 / 3) * (2 / 3) ^ 775) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m775

theorem dc_neg_of_ge_m775 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 775)) / 16 + G / (64 * 3 ^ 775))
        + epeakE s 775)
    (hs : 2107 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m775

end CollatzConjecture.EPeakDcThresholdsExt96
