import Collatz.Community.Ledger.EPeakDcThresholdsExt107

/- [lean-e] dc sign thresholds m=880..887 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext108/109 unlanded at claim time, imports landed Ext107 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt110

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m880 : epeakE 2391 880 < (1 + (8 / 3) * (2 / 3) ^ 880) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2391) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2391) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2391 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 879) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 880) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 881) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 880) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m880 {s : ℕ} (hs : 2391 ≤ s) :
    epeakE s 880 < (1 + (8 / 3) * (2 / 3) ^ 880) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m880

theorem dc_neg_of_ge_m880 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 880)) / 16 + G / (64 * 3 ^ 880))
        + epeakE s 880)
    (hs : 2391 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m880

theorem threshold_m881 : epeakE 2394 881 < (1 + (8 / 3) * (2 / 3) ^ 881) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2394) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2394) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2394 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 880) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 881) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 882) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 881) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m881 {s : ℕ} (hs : 2394 ≤ s) :
    epeakE s 881 < (1 + (8 / 3) * (2 / 3) ^ 881) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m881

theorem dc_neg_of_ge_m881 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 881)) / 16 + G / (64 * 3 ^ 881))
        + epeakE s 881)
    (hs : 2394 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m881

theorem threshold_m882 : epeakE 2397 882 < (1 + (8 / 3) * (2 / 3) ^ 882) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2397) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2397) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2397 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 881) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 882) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 883) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 882) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m882 {s : ℕ} (hs : 2397 ≤ s) :
    epeakE s 882 < (1 + (8 / 3) * (2 / 3) ^ 882) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m882

theorem dc_neg_of_ge_m882 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 882)) / 16 + G / (64 * 3 ^ 882))
        + epeakE s 882)
    (hs : 2397 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m882

theorem threshold_m883 : epeakE 2399 883 < (1 + (8 / 3) * (2 / 3) ^ 883) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2399) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2399) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2399 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 882) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 883) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 884) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 883) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m883 {s : ℕ} (hs : 2399 ≤ s) :
    epeakE s 883 < (1 + (8 / 3) * (2 / 3) ^ 883) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m883

theorem dc_neg_of_ge_m883 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 883)) / 16 + G / (64 * 3 ^ 883))
        + epeakE s 883)
    (hs : 2399 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m883

theorem threshold_m884 : epeakE 2402 884 < (1 + (8 / 3) * (2 / 3) ^ 884) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2402) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2402) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2402 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 883) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 884) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 885) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 884) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m884 {s : ℕ} (hs : 2402 ≤ s) :
    epeakE s 884 < (1 + (8 / 3) * (2 / 3) ^ 884) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m884

theorem dc_neg_of_ge_m884 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 884)) / 16 + G / (64 * 3 ^ 884))
        + epeakE s 884)
    (hs : 2402 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m884

theorem threshold_m885 : epeakE 2405 885 < (1 + (8 / 3) * (2 / 3) ^ 885) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2405) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2405) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2405 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 884) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 885) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 886) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 885) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m885 {s : ℕ} (hs : 2405 ≤ s) :
    epeakE s 885 < (1 + (8 / 3) * (2 / 3) ^ 885) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m885

theorem dc_neg_of_ge_m885 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 885)) / 16 + G / (64 * 3 ^ 885))
        + epeakE s 885)
    (hs : 2405 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m885

theorem threshold_m886 : epeakE 2408 886 < (1 + (8 / 3) * (2 / 3) ^ 886) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2408) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2408) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2408 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 885) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 886) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 887) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 886) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m886 {s : ℕ} (hs : 2408 ≤ s) :
    epeakE s 886 < (1 + (8 / 3) * (2 / 3) ^ 886) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m886

theorem dc_neg_of_ge_m886 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 886)) / 16 + G / (64 * 3 ^ 886))
        + epeakE s 886)
    (hs : 2408 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m886

theorem threshold_m887 : epeakE 2410 887 < (1 + (8 / 3) * (2 / 3) ^ 887) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2410) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2410) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2410 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 886) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 887) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 888) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 887) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m887 {s : ℕ} (hs : 2410 ≤ s) :
    epeakE s 887 < (1 + (8 / 3) * (2 / 3) ^ 887) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m887

theorem dc_neg_of_ge_m887 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 887)) / 16 + G / (64 * 3 ^ 887))
        + epeakE s 887)
    (hs : 2410 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m887

end CollatzConjecture.EPeakDcThresholdsExt110
