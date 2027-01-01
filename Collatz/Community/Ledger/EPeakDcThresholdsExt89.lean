import Collatz.Community.Ledger.EPeakDcThresholdsExt88

/- [lean-e] dc sign thresholds m=712..719 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Imports landed Ext88 as specified.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt89

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m712 : epeakE 1936 712 < (1 + (8 / 3) * (2 / 3) ^ 712) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1936) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1936) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1936 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 711) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 712) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 713) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 712) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m712 {s : ℕ} (hs : 1936 ≤ s) :
    epeakE s 712 < (1 + (8 / 3) * (2 / 3) ^ 712) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m712

theorem dc_neg_of_ge_m712 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 712)) / 16 + G / (64 * 3 ^ 712))
        + epeakE s 712)
    (hs : 1936 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m712

theorem threshold_m713 : epeakE 1939 713 < (1 + (8 / 3) * (2 / 3) ^ 713) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1939) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1939) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1939 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 712) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 713) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 714) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 713) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m713 {s : ℕ} (hs : 1939 ≤ s) :
    epeakE s 713 < (1 + (8 / 3) * (2 / 3) ^ 713) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m713

theorem dc_neg_of_ge_m713 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 713)) / 16 + G / (64 * 3 ^ 713))
        + epeakE s 713)
    (hs : 1939 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m713

theorem threshold_m714 : epeakE 1941 714 < (1 + (8 / 3) * (2 / 3) ^ 714) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1941) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1941) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1941 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 713) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 714) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 715) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 714) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m714 {s : ℕ} (hs : 1941 ≤ s) :
    epeakE s 714 < (1 + (8 / 3) * (2 / 3) ^ 714) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m714

theorem dc_neg_of_ge_m714 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 714)) / 16 + G / (64 * 3 ^ 714))
        + epeakE s 714)
    (hs : 1941 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m714

theorem threshold_m715 : epeakE 1944 715 < (1 + (8 / 3) * (2 / 3) ^ 715) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1944) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1944) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1944 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 714) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 715) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 716) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 715) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m715 {s : ℕ} (hs : 1944 ≤ s) :
    epeakE s 715 < (1 + (8 / 3) * (2 / 3) ^ 715) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m715

theorem dc_neg_of_ge_m715 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 715)) / 16 + G / (64 * 3 ^ 715))
        + epeakE s 715)
    (hs : 1944 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m715

theorem threshold_m716 : epeakE 1947 716 < (1 + (8 / 3) * (2 / 3) ^ 716) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1947) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1947) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1947 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 715) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 716) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 717) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 716) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m716 {s : ℕ} (hs : 1947 ≤ s) :
    epeakE s 716 < (1 + (8 / 3) * (2 / 3) ^ 716) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m716

theorem dc_neg_of_ge_m716 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 716)) / 16 + G / (64 * 3 ^ 716))
        + epeakE s 716)
    (hs : 1947 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m716

theorem threshold_m717 : epeakE 1950 717 < (1 + (8 / 3) * (2 / 3) ^ 717) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1950) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1950) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1950 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 716) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 717) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 718) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 717) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m717 {s : ℕ} (hs : 1950 ≤ s) :
    epeakE s 717 < (1 + (8 / 3) * (2 / 3) ^ 717) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m717

theorem dc_neg_of_ge_m717 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 717)) / 16 + G / (64 * 3 ^ 717))
        + epeakE s 717)
    (hs : 1950 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m717

theorem threshold_m718 : epeakE 1952 718 < (1 + (8 / 3) * (2 / 3) ^ 718) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1952) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1952) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1952 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 717) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 718) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 719) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 718) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m718 {s : ℕ} (hs : 1952 ≤ s) :
    epeakE s 718 < (1 + (8 / 3) * (2 / 3) ^ 718) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m718

theorem dc_neg_of_ge_m718 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 718)) / 16 + G / (64 * 3 ^ 718))
        + epeakE s 718)
    (hs : 1952 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m718

theorem threshold_m719 : epeakE 1955 719 < (1 + (8 / 3) * (2 / 3) ^ 719) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1955) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1955) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1955 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 718) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 719) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 720) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 719) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m719 {s : ℕ} (hs : 1955 ≤ s) :
    epeakE s 719 < (1 + (8 / 3) * (2 / 3) ^ 719) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m719

theorem dc_neg_of_ge_m719 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 719)) / 16 + G / (64 * 3 ^ 719))
        + epeakE s 719)
    (hs : 1955 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m719

end CollatzConjecture.EPeakDcThresholdsExt89
