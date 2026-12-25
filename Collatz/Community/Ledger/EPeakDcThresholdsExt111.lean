import Collatz.Community.Ledger.EPeakDcThresholdsExt107

/- [lean-e] dc sign thresholds m=888..895 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt107; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt111

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m888 : epeakE 2413 888 < (1 + (8 / 3) * (2 / 3) ^ 888) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2413) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2413) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2413 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 887) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 888) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 889) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 888) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m888 {s : ℕ} (hs : 2413 ≤ s) :
    epeakE s 888 < (1 + (8 / 3) * (2 / 3) ^ 888) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m888

theorem dc_neg_of_ge_m888 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 888)) / 16 + G / (64 * 3 ^ 888))
        + epeakE s 888)
    (hs : 2413 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m888

theorem threshold_m889 : epeakE 2416 889 < (1 + (8 / 3) * (2 / 3) ^ 889) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2416) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2416) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2416 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 888) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 889) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 890) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 889) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m889 {s : ℕ} (hs : 2416 ≤ s) :
    epeakE s 889 < (1 + (8 / 3) * (2 / 3) ^ 889) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m889

theorem dc_neg_of_ge_m889 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 889)) / 16 + G / (64 * 3 ^ 889))
        + epeakE s 889)
    (hs : 2416 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m889

theorem threshold_m890 : epeakE 2418 890 < (1 + (8 / 3) * (2 / 3) ^ 890) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2418) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2418) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2418 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 889) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 890) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 891) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 890) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m890 {s : ℕ} (hs : 2418 ≤ s) :
    epeakE s 890 < (1 + (8 / 3) * (2 / 3) ^ 890) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m890

theorem dc_neg_of_ge_m890 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 890)) / 16 + G / (64 * 3 ^ 890))
        + epeakE s 890)
    (hs : 2418 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m890

theorem threshold_m891 : epeakE 2421 891 < (1 + (8 / 3) * (2 / 3) ^ 891) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2421) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2421) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2421 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 890) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 891) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 892) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 891) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m891 {s : ℕ} (hs : 2421 ≤ s) :
    epeakE s 891 < (1 + (8 / 3) * (2 / 3) ^ 891) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m891

theorem dc_neg_of_ge_m891 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 891)) / 16 + G / (64 * 3 ^ 891))
        + epeakE s 891)
    (hs : 2421 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m891

theorem threshold_m892 : epeakE 2424 892 < (1 + (8 / 3) * (2 / 3) ^ 892) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2424) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2424) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2424 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 891) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 892) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 893) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 892) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m892 {s : ℕ} (hs : 2424 ≤ s) :
    epeakE s 892 < (1 + (8 / 3) * (2 / 3) ^ 892) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m892

theorem dc_neg_of_ge_m892 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 892)) / 16 + G / (64 * 3 ^ 892))
        + epeakE s 892)
    (hs : 2424 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m892

theorem threshold_m893 : epeakE 2426 893 < (1 + (8 / 3) * (2 / 3) ^ 893) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2426) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2426) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2426 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 892) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 893) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 894) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 893) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m893 {s : ℕ} (hs : 2426 ≤ s) :
    epeakE s 893 < (1 + (8 / 3) * (2 / 3) ^ 893) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m893

theorem dc_neg_of_ge_m893 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 893)) / 16 + G / (64 * 3 ^ 893))
        + epeakE s 893)
    (hs : 2426 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m893

theorem threshold_m894 : epeakE 2429 894 < (1 + (8 / 3) * (2 / 3) ^ 894) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2429) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2429) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2429 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 893) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 894) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 895) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 894) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m894 {s : ℕ} (hs : 2429 ≤ s) :
    epeakE s 894 < (1 + (8 / 3) * (2 / 3) ^ 894) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m894

theorem dc_neg_of_ge_m894 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 894)) / 16 + G / (64 * 3 ^ 894))
        + epeakE s 894)
    (hs : 2429 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m894

theorem threshold_m895 : epeakE 2432 895 < (1 + (8 / 3) * (2 / 3) ^ 895) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2432) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2432) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2432 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 894) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 895) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 896) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 895) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m895 {s : ℕ} (hs : 2432 ≤ s) :
    epeakE s 895 < (1 + (8 / 3) * (2 / 3) ^ 895) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m895

theorem dc_neg_of_ge_m895 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 895)) / 16 + G / (64 * 3 ^ 895))
        + epeakE s 895)
    (hs : 2432 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m895

end CollatzConjecture.EPeakDcThresholdsExt111
