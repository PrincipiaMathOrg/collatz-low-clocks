import Collatz.Community.Ledger.EPeakDcThresholdsExt39

/- [lean-e] dc sign thresholds m=320..327 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers; 128-chunk exponent-split
norm_num proof. B-B0/P bounds and fac/dc identification NOT
established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt40

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m320 : epeakE 874 320 < (1 + (8 / 3) * (2 / 3) ^ 320) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 874) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 874) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 320) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 320) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (874 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (320 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (320 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m320 {s : ℕ} (hs : 874 ≤ s) :
    epeakE s 320 < (1 + (8 / 3) * (2 / 3) ^ 320) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m320

theorem dc_neg_of_ge_m320 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 320)) / 16 + G / (64 * 3 ^ 320))
        + epeakE s 320)
    (hs : 874 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m320

theorem threshold_m321 : epeakE 877 321 < (1 + (8 / 3) * (2 / 3) ^ 321) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 877) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 877) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 321) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 321) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (877 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (321 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (321 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m321 {s : ℕ} (hs : 877 ≤ s) :
    epeakE s 321 < (1 + (8 / 3) * (2 / 3) ^ 321) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m321

theorem dc_neg_of_ge_m321 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 321)) / 16 + G / (64 * 3 ^ 321))
        + epeakE s 321)
    (hs : 877 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m321

theorem threshold_m322 : epeakE 879 322 < (1 + (8 / 3) * (2 / 3) ^ 322) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 879) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 879) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 322) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 322) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (879 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (322 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (322 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m322 {s : ℕ} (hs : 879 ≤ s) :
    epeakE s 322 < (1 + (8 / 3) * (2 / 3) ^ 322) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m322

theorem dc_neg_of_ge_m322 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 322)) / 16 + G / (64 * 3 ^ 322))
        + epeakE s 322)
    (hs : 879 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m322

theorem threshold_m323 : epeakE 882 323 < (1 + (8 / 3) * (2 / 3) ^ 323) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 882) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 882) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 323) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 323) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (882 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (323 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (323 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m323 {s : ℕ} (hs : 882 ≤ s) :
    epeakE s 323 < (1 + (8 / 3) * (2 / 3) ^ 323) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m323

theorem dc_neg_of_ge_m323 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 323)) / 16 + G / (64 * 3 ^ 323))
        + epeakE s 323)
    (hs : 882 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m323

theorem threshold_m324 : epeakE 885 324 < (1 + (8 / 3) * (2 / 3) ^ 324) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 885) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 885) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 324) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 324) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (885 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (324 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (324 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m324 {s : ℕ} (hs : 885 ≤ s) :
    epeakE s 324 < (1 + (8 / 3) * (2 / 3) ^ 324) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m324

theorem dc_neg_of_ge_m324 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 324)) / 16 + G / (64 * 3 ^ 324))
        + epeakE s 324)
    (hs : 885 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m324

theorem threshold_m325 : epeakE 887 325 < (1 + (8 / 3) * (2 / 3) ^ 325) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 887) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 887) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 325) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 325) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (887 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (325 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (325 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m325 {s : ℕ} (hs : 887 ≤ s) :
    epeakE s 325 < (1 + (8 / 3) * (2 / 3) ^ 325) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m325

theorem dc_neg_of_ge_m325 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 325)) / 16 + G / (64 * 3 ^ 325))
        + epeakE s 325)
    (hs : 887 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m325

theorem threshold_m326 : epeakE 890 326 < (1 + (8 / 3) * (2 / 3) ^ 326) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 890) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 890) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 326) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 326) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (890 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (326 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (326 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m326 {s : ℕ} (hs : 890 ≤ s) :
    epeakE s 326 < (1 + (8 / 3) * (2 / 3) ^ 326) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m326

theorem dc_neg_of_ge_m326 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 326)) / 16 + G / (64 * 3 ^ 326))
        + epeakE s 326)
    (hs : 890 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m326

theorem threshold_m327 : epeakE 893 327 < (1 + (8 / 3) * (2 / 3) ^ 327) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 893) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 893) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 327) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 327) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (893 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (327 - 1)) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (327 + 1)) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m327 {s : ℕ} (hs : 893 ≤ s) :
    epeakE s 327 < (1 + (8 / 3) * (2 / 3) ^ 327) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m327

theorem dc_neg_of_ge_m327 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 327)) / 16 + G / (64 * 3 ^ 327))
        + epeakE s 327)
    (hs : 893 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m327

end CollatzConjecture.EPeakDcThresholdsExt40
