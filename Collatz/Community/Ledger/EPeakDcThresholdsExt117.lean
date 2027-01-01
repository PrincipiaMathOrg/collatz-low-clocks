import Collatz.Community.Ledger.EPeakDcThresholdsExt109

/- [lean-e] dc sign thresholds m=936..943 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt117

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m936 : epeakE 2543 936 < (1 + (8 / 3) * (2 / 3) ^ 936) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2543) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2543) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2543 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 935) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 936) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 937) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 936) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m936 {s : ℕ} (hs : 2543 ≤ s) :
    epeakE s 936 < (1 + (8 / 3) * (2 / 3) ^ 936) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m936

theorem dc_neg_of_ge_m936 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 936)) / 16 + G / (64 * 3 ^ 936))
        + epeakE s 936)
    (hs : 2543 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m936

theorem threshold_m937 : epeakE 2546 937 < (1 + (8 / 3) * (2 / 3) ^ 937) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2546) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2546) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2546 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 936) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 937) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 938) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 937) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m937 {s : ℕ} (hs : 2546 ≤ s) :
    epeakE s 937 < (1 + (8 / 3) * (2 / 3) ^ 937) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m937

theorem dc_neg_of_ge_m937 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 937)) / 16 + G / (64 * 3 ^ 937))
        + epeakE s 937)
    (hs : 2546 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m937

theorem threshold_m938 : epeakE 2548 938 < (1 + (8 / 3) * (2 / 3) ^ 938) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2548) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2548) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2548 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 937) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 938) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 939) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 938) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m938 {s : ℕ} (hs : 2548 ≤ s) :
    epeakE s 938 < (1 + (8 / 3) * (2 / 3) ^ 938) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m938

theorem dc_neg_of_ge_m938 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 938)) / 16 + G / (64 * 3 ^ 938))
        + epeakE s 938)
    (hs : 2548 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m938

theorem threshold_m939 : epeakE 2551 939 < (1 + (8 / 3) * (2 / 3) ^ 939) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2551) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2551) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2551 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 938) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 939) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 940) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 939) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m939 {s : ℕ} (hs : 2551 ≤ s) :
    epeakE s 939 < (1 + (8 / 3) * (2 / 3) ^ 939) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m939

theorem dc_neg_of_ge_m939 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 939)) / 16 + G / (64 * 3 ^ 939))
        + epeakE s 939)
    (hs : 2551 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m939

theorem threshold_m940 : epeakE 2554 940 < (1 + (8 / 3) * (2 / 3) ^ 940) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2554) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2554) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2554 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 939) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 940) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 941) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 940) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m940 {s : ℕ} (hs : 2554 ≤ s) :
    epeakE s 940 < (1 + (8 / 3) * (2 / 3) ^ 940) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m940

theorem dc_neg_of_ge_m940 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 940)) / 16 + G / (64 * 3 ^ 940))
        + epeakE s 940)
    (hs : 2554 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m940

theorem threshold_m941 : epeakE 2557 941 < (1 + (8 / 3) * (2 / 3) ^ 941) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2557) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2557) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2557 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 940) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 941) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 942) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 941) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m941 {s : ℕ} (hs : 2557 ≤ s) :
    epeakE s 941 < (1 + (8 / 3) * (2 / 3) ^ 941) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m941

theorem dc_neg_of_ge_m941 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 941)) / 16 + G / (64 * 3 ^ 941))
        + epeakE s 941)
    (hs : 2557 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m941

theorem threshold_m942 : epeakE 2559 942 < (1 + (8 / 3) * (2 / 3) ^ 942) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2559) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2559) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2559 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 941) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 942) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 943) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 942) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m942 {s : ℕ} (hs : 2559 ≤ s) :
    epeakE s 942 < (1 + (8 / 3) * (2 / 3) ^ 942) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m942

theorem dc_neg_of_ge_m942 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 942)) / 16 + G / (64 * 3 ^ 942))
        + epeakE s 942)
    (hs : 2559 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m942

theorem threshold_m943 : epeakE 2562 943 < (1 + (8 / 3) * (2 / 3) ^ 943) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2562) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2562) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2562 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 942) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 943) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 944) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 943) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m943 {s : ℕ} (hs : 2562 ≤ s) :
    epeakE s 943 < (1 + (8 / 3) * (2 / 3) ^ 943) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m943

theorem dc_neg_of_ge_m943 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 943)) / 16 + G / (64 * 3 ^ 943))
        + epeakE s 943)
    (hs : 2562 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m943

end CollatzConjecture.EPeakDcThresholdsExt117
