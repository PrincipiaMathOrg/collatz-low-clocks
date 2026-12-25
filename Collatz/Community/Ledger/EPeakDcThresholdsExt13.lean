import Collatz.Community.Ledger.EPeakDcThresholdsExt12

/- [lean-e] dc sign thresholds m=104..111 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt13

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m104 : epeakE 289 104 < (1 + (8 / 3) * (2 / 3) ^ 104) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 289) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 289) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (289 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m104 {s : ℕ} (hs : 289 ≤ s) :
    epeakE s 104 < (1 + (8 / 3) * (2 / 3) ^ 104) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m104

theorem dc_neg_of_ge_m104 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 104)) / 16 + G / (64 * 3 ^ 104))
        + epeakE s 104)
    (hs : 289 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m104

theorem threshold_m105 : epeakE 291 105 < (1 + (8 / 3) * (2 / 3) ^ 105) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 291) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 291) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (291 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m105 {s : ℕ} (hs : 291 ≤ s) :
    epeakE s 105 < (1 + (8 / 3) * (2 / 3) ^ 105) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m105

theorem dc_neg_of_ge_m105 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 105)) / 16 + G / (64 * 3 ^ 105))
        + epeakE s 105)
    (hs : 291 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m105

theorem threshold_m106 : epeakE 294 106 < (1 + (8 / 3) * (2 / 3) ^ 106) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 294) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 294) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (294 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m106 {s : ℕ} (hs : 294 ≤ s) :
    epeakE s 106 < (1 + (8 / 3) * (2 / 3) ^ 106) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m106

theorem dc_neg_of_ge_m106 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 106)) / 16 + G / (64 * 3 ^ 106))
        + epeakE s 106)
    (hs : 294 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m106

theorem threshold_m107 : epeakE 297 107 < (1 + (8 / 3) * (2 / 3) ^ 107) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 297) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 297) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (297 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m107 {s : ℕ} (hs : 297 ≤ s) :
    epeakE s 107 < (1 + (8 / 3) * (2 / 3) ^ 107) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m107

theorem dc_neg_of_ge_m107 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 107)) / 16 + G / (64 * 3 ^ 107))
        + epeakE s 107)
    (hs : 297 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m107

theorem threshold_m108 : epeakE 300 108 < (1 + (8 / 3) * (2 / 3) ^ 108) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 300) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 300) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (300 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m108 {s : ℕ} (hs : 300 ≤ s) :
    epeakE s 108 < (1 + (8 / 3) * (2 / 3) ^ 108) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m108

theorem dc_neg_of_ge_m108 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 108)) / 16 + G / (64 * 3 ^ 108))
        + epeakE s 108)
    (hs : 300 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m108

theorem threshold_m109 : epeakE 302 109 < (1 + (8 / 3) * (2 / 3) ^ 109) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 302) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 302) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (302 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m109 {s : ℕ} (hs : 302 ≤ s) :
    epeakE s 109 < (1 + (8 / 3) * (2 / 3) ^ 109) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m109

theorem dc_neg_of_ge_m109 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 109)) / 16 + G / (64 * 3 ^ 109))
        + epeakE s 109)
    (hs : 302 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m109

theorem threshold_m110 : epeakE 305 110 < (1 + (8 / 3) * (2 / 3) ^ 110) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 305) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 305) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (305 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m110 {s : ℕ} (hs : 305 ≤ s) :
    epeakE s 110 < (1 + (8 / 3) * (2 / 3) ^ 110) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m110

theorem dc_neg_of_ge_m110 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 110)) / 16 + G / (64 * 3 ^ 110))
        + epeakE s 110)
    (hs : 305 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m110

theorem threshold_m111 : epeakE 308 111 < (1 + (8 / 3) * (2 / 3) ^ 111) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 308) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 308) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (308 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m111 {s : ℕ} (hs : 308 ≤ s) :
    epeakE s 111 < (1 + (8 / 3) * (2 / 3) ^ 111) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m111

theorem dc_neg_of_ge_m111 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 111)) / 16 + G / (64 * 3 ^ 111))
        + epeakE s 111)
    (hs : 308 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m111

end CollatzConjecture.EPeakDcThresholdsExt13
