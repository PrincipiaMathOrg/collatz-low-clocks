import Collatz.Community.Ledger.EPeakDcThresholdsExt85

/- [lean-e] dc sign thresholds m=704..711 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext86/87 held by tcejvan19, Ext87 unlanded at claim time, so imports landed Ext85 (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt88

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m704 : epeakE 1914 704 < (1 + (8 / 3) * (2 / 3) ^ 704) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1914) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1914) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1914 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 703) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 704) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 705) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 704) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m704 {s : ℕ} (hs : 1914 ≤ s) :
    epeakE s 704 < (1 + (8 / 3) * (2 / 3) ^ 704) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m704

theorem dc_neg_of_ge_m704 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 704)) / 16 + G / (64 * 3 ^ 704))
        + epeakE s 704)
    (hs : 1914 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m704

theorem threshold_m705 : epeakE 1917 705 < (1 + (8 / 3) * (2 / 3) ^ 705) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1917) = ((108 / 125 : ℝ) ^ 128) ^ 14 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1917) = ((2 / 3 : ℝ) ^ 128) ^ 14 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1917 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 704) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 705) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 706) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 705) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m705 {s : ℕ} (hs : 1917 ≤ s) :
    epeakE s 705 < (1 + (8 / 3) * (2 / 3) ^ 705) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m705

theorem dc_neg_of_ge_m705 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 705)) / 16 + G / (64 * 3 ^ 705))
        + epeakE s 705)
    (hs : 1917 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m705

theorem threshold_m706 : epeakE 1920 706 < (1 + (8 / 3) * (2 / 3) ^ 706) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1920) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1920) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1920 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 705) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 706) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 707) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 706) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m706 {s : ℕ} (hs : 1920 ≤ s) :
    epeakE s 706 < (1 + (8 / 3) * (2 / 3) ^ 706) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m706

theorem dc_neg_of_ge_m706 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 706)) / 16 + G / (64 * 3 ^ 706))
        + epeakE s 706)
    (hs : 1920 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m706

theorem threshold_m707 : epeakE 1923 707 < (1 + (8 / 3) * (2 / 3) ^ 707) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1923) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1923) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1923 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 706) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 707) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 708) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 707) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m707 {s : ℕ} (hs : 1923 ≤ s) :
    epeakE s 707 < (1 + (8 / 3) * (2 / 3) ^ 707) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m707

theorem dc_neg_of_ge_m707 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 707)) / 16 + G / (64 * 3 ^ 707))
        + epeakE s 707)
    (hs : 1923 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m707

theorem threshold_m708 : epeakE 1925 708 < (1 + (8 / 3) * (2 / 3) ^ 708) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1925) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1925) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1925 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 707) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 708) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 709) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 708) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m708 {s : ℕ} (hs : 1925 ≤ s) :
    epeakE s 708 < (1 + (8 / 3) * (2 / 3) ^ 708) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m708

theorem dc_neg_of_ge_m708 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 708)) / 16 + G / (64 * 3 ^ 708))
        + epeakE s 708)
    (hs : 1925 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m708

theorem threshold_m709 : epeakE 1928 709 < (1 + (8 / 3) * (2 / 3) ^ 709) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1928) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1928) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1928 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 708) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 709) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 710) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 709) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m709 {s : ℕ} (hs : 1928 ≤ s) :
    epeakE s 709 < (1 + (8 / 3) * (2 / 3) ^ 709) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m709

theorem dc_neg_of_ge_m709 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 709)) / 16 + G / (64 * 3 ^ 709))
        + epeakE s 709)
    (hs : 1928 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m709

theorem threshold_m710 : epeakE 1931 710 < (1 + (8 / 3) * (2 / 3) ^ 710) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1931) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1931) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1931 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 709) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 710) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 711) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 710) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m710 {s : ℕ} (hs : 1931 ≤ s) :
    epeakE s 710 < (1 + (8 / 3) * (2 / 3) ^ 710) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m710

theorem dc_neg_of_ge_m710 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 710)) / 16 + G / (64 * 3 ^ 710))
        + epeakE s 710)
    (hs : 1931 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m710

theorem threshold_m711 : epeakE 1933 711 < (1 + (8 / 3) * (2 / 3) ^ 711) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1933) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1933) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1933 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 710) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 711) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 712) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 711) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m711 {s : ℕ} (hs : 1933 ≤ s) :
    epeakE s 711 < (1 + (8 / 3) * (2 / 3) ^ 711) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m711

theorem dc_neg_of_ge_m711 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 711)) / 16 + G / (64 * 3 ^ 711))
        + epeakE s 711)
    (hs : 1933 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m711

end CollatzConjecture.EPeakDcThresholdsExt88
