import Collatz.Community.Ledger.EPeakDcThresholdsExt229

/- [lean-e] dc sign thresholds m=1864..1871 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext230-232 held unlanded at claim time, imports landed Ext229 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt233

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1864 : epeakE 5057 1864 < (1 + (8 / 3) * (2 / 3) ^ 1864) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5057) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5057) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5057 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1863) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1864) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1865) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1864) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1864 {s : ℕ} (hs : 5057 ≤ s) :
    epeakE s 1864 < (1 + (8 / 3) * (2 / 3) ^ 1864) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1864

theorem dc_neg_of_ge_m1864 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1864)) / 16 + G / (64 * 3 ^ 1864))
        + epeakE s 1864)
    (hs : 5057 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1864

theorem threshold_m1865 : epeakE 5060 1865 < (1 + (8 / 3) * (2 / 3) ^ 1865) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5060) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5060) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5060 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1864) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1865) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1866) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1865) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1865 {s : ℕ} (hs : 5060 ≤ s) :
    epeakE s 1865 < (1 + (8 / 3) * (2 / 3) ^ 1865) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1865

theorem dc_neg_of_ge_m1865 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1865)) / 16 + G / (64 * 3 ^ 1865))
        + epeakE s 1865)
    (hs : 5060 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1865

theorem threshold_m1866 : epeakE 5063 1866 < (1 + (8 / 3) * (2 / 3) ^ 1866) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5063) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5063) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5063 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1865) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1866) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1867) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1866) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1866 {s : ℕ} (hs : 5063 ≤ s) :
    epeakE s 1866 < (1 + (8 / 3) * (2 / 3) ^ 1866) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1866

theorem dc_neg_of_ge_m1866 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1866)) / 16 + G / (64 * 3 ^ 1866))
        + epeakE s 1866)
    (hs : 5063 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1866

theorem threshold_m1867 : epeakE 5066 1867 < (1 + (8 / 3) * (2 / 3) ^ 1867) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5066) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5066) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5066 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1866) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1867) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1868) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1867) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1867 {s : ℕ} (hs : 5066 ≤ s) :
    epeakE s 1867 < (1 + (8 / 3) * (2 / 3) ^ 1867) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1867

theorem dc_neg_of_ge_m1867 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1867)) / 16 + G / (64 * 3 ^ 1867))
        + epeakE s 1867)
    (hs : 5066 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1867

theorem threshold_m1868 : epeakE 5068 1868 < (1 + (8 / 3) * (2 / 3) ^ 1868) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5068) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5068) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5068 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1867) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1868) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1869) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1868) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1868 {s : ℕ} (hs : 5068 ≤ s) :
    epeakE s 1868 < (1 + (8 / 3) * (2 / 3) ^ 1868) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1868

theorem dc_neg_of_ge_m1868 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1868)) / 16 + G / (64 * 3 ^ 1868))
        + epeakE s 1868)
    (hs : 5068 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1868

theorem threshold_m1869 : epeakE 5071 1869 < (1 + (8 / 3) * (2 / 3) ^ 1869) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5071) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5071) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5071 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1868) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1869) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1870) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1869) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1869 {s : ℕ} (hs : 5071 ≤ s) :
    epeakE s 1869 < (1 + (8 / 3) * (2 / 3) ^ 1869) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1869

theorem dc_neg_of_ge_m1869 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1869)) / 16 + G / (64 * 3 ^ 1869))
        + epeakE s 1869)
    (hs : 5071 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1869

theorem threshold_m1870 : epeakE 5074 1870 < (1 + (8 / 3) * (2 / 3) ^ 1870) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5074) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5074) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5074 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1869) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1870) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1871) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1870) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1870 {s : ℕ} (hs : 5074 ≤ s) :
    epeakE s 1870 < (1 + (8 / 3) * (2 / 3) ^ 1870) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1870

theorem dc_neg_of_ge_m1870 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1870)) / 16 + G / (64 * 3 ^ 1870))
        + epeakE s 1870)
    (hs : 5074 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1870

theorem threshold_m1871 : epeakE 5076 1871 < (1 + (8 / 3) * (2 / 3) ^ 1871) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5076) = ((108 / 125 : ℝ) ^ 128) ^ 39 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5076) = ((2 / 3 : ℝ) ^ 128) ^ 39 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5076 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1870) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1871) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1872) = ((3 : ℝ) ^ 128) ^ 14 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1871) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1871 {s : ℕ} (hs : 5076 ≤ s) :
    epeakE s 1871 < (1 + (8 / 3) * (2 / 3) ^ 1871) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1871

theorem dc_neg_of_ge_m1871 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1871)) / 16 + G / (64 * 3 ^ 1871))
        + epeakE s 1871)
    (hs : 5076 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1871

end CollatzConjecture.EPeakDcThresholdsExt233
