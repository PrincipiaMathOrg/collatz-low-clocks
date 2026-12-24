import Collatz.Community.Ledger.EPeakDcThresholdsExt29

/- [lean-e] dc sign thresholds m=248..255 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports Ext29 (Ext30 held by
bradley, not yet landed; proof uses only epeakE + Ext2 lemmas).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt31

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m248 : epeakE 679 248 < (1 + (8 / 3) * (2 / 3) ^ 248) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 679) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 679) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (679 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m248 {s : ℕ} (hs : 679 ≤ s) :
    epeakE s 248 < (1 + (8 / 3) * (2 / 3) ^ 248) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m248

theorem dc_neg_of_ge_m248 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 248)) / 16 + G / (64 * 3 ^ 248))
        + epeakE s 248)
    (hs : 679 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m248

theorem threshold_m249 : epeakE 682 249 < (1 + (8 / 3) * (2 / 3) ^ 249) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 682) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 682) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (682 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m249 {s : ℕ} (hs : 682 ≤ s) :
    epeakE s 249 < (1 + (8 / 3) * (2 / 3) ^ 249) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m249

theorem dc_neg_of_ge_m249 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 249)) / 16 + G / (64 * 3 ^ 249))
        + epeakE s 249)
    (hs : 682 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m249

theorem threshold_m250 : epeakE 684 250 < (1 + (8 / 3) * (2 / 3) ^ 250) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 684) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 684) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (684 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m250 {s : ℕ} (hs : 684 ≤ s) :
    epeakE s 250 < (1 + (8 / 3) * (2 / 3) ^ 250) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m250

theorem dc_neg_of_ge_m250 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 250)) / 16 + G / (64 * 3 ^ 250))
        + epeakE s 250)
    (hs : 684 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m250

theorem threshold_m251 : epeakE 687 251 < (1 + (8 / 3) * (2 / 3) ^ 251) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 687) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 687) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (687 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m251 {s : ℕ} (hs : 687 ≤ s) :
    epeakE s 251 < (1 + (8 / 3) * (2 / 3) ^ 251) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m251

theorem dc_neg_of_ge_m251 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 251)) / 16 + G / (64 * 3 ^ 251))
        + epeakE s 251)
    (hs : 687 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m251

theorem threshold_m252 : epeakE 690 252 < (1 + (8 / 3) * (2 / 3) ^ 252) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 690) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 690) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (690 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m252 {s : ℕ} (hs : 690 ≤ s) :
    epeakE s 252 < (1 + (8 / 3) * (2 / 3) ^ 252) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m252

theorem dc_neg_of_ge_m252 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 252)) / 16 + G / (64 * 3 ^ 252))
        + epeakE s 252)
    (hs : 690 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m252

theorem threshold_m253 : epeakE 692 253 < (1 + (8 / 3) * (2 / 3) ^ 253) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 692) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 692) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (692 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m253 {s : ℕ} (hs : 692 ≤ s) :
    epeakE s 253 < (1 + (8 / 3) * (2 / 3) ^ 253) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m253

theorem dc_neg_of_ge_m253 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 253)) / 16 + G / (64 * 3 ^ 253))
        + epeakE s 253)
    (hs : 692 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m253

theorem threshold_m254 : epeakE 695 254 < (1 + (8 / 3) * (2 / 3) ^ 254) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 695) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 695) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (695 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m254 {s : ℕ} (hs : 695 ≤ s) :
    epeakE s 254 < (1 + (8 / 3) * (2 / 3) ^ 254) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m254

theorem dc_neg_of_ge_m254 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 254)) / 16 + G / (64 * 3 ^ 254))
        + epeakE s 254)
    (hs : 695 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m254

theorem threshold_m255 : epeakE 698 255 < (1 + (8 / 3) * (2 / 3) ^ 255) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 698) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 698) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (698 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m255 {s : ℕ} (hs : 698 ≤ s) :
    epeakE s 255 < (1 + (8 / 3) * (2 / 3) ^ 255) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m255

theorem dc_neg_of_ge_m255 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 255)) / 16 + G / (64 * 3 ^ 255))
        + epeakE s 255)
    (hs : 698 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m255

end CollatzConjecture.EPeakDcThresholdsExt31
