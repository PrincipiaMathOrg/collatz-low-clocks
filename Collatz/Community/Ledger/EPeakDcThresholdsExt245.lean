import Collatz.Community.Ledger.EPeakDcThresholdsExt230

/- [lean-e] dc sign thresholds m=1960..1967 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt245

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1960 : epeakE 5318 1960 < (1 + (8 / 3) * (2 / 3) ^ 1960) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5318) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5318) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5318 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1959) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1960) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1961) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1960) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1960 {s : ℕ} (hs : 5318 ≤ s) :
    epeakE s 1960 < (1 + (8 / 3) * (2 / 3) ^ 1960) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1960

theorem dc_neg_of_ge_m1960 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1960)) / 16 + G / (64 * 3 ^ 1960))
        + epeakE s 1960)
    (hs : 5318 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1960

theorem threshold_m1961 : epeakE 5320 1961 < (1 + (8 / 3) * (2 / 3) ^ 1961) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5320) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5320) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5320 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1960) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1961) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1962) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1961) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1961 {s : ℕ} (hs : 5320 ≤ s) :
    epeakE s 1961 < (1 + (8 / 3) * (2 / 3) ^ 1961) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1961

theorem dc_neg_of_ge_m1961 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1961)) / 16 + G / (64 * 3 ^ 1961))
        + epeakE s 1961)
    (hs : 5320 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1961

theorem threshold_m1962 : epeakE 5323 1962 < (1 + (8 / 3) * (2 / 3) ^ 1962) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5323) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5323) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5323 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1961) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1962) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1963) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1962) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1962 {s : ℕ} (hs : 5323 ≤ s) :
    epeakE s 1962 < (1 + (8 / 3) * (2 / 3) ^ 1962) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1962

theorem dc_neg_of_ge_m1962 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1962)) / 16 + G / (64 * 3 ^ 1962))
        + epeakE s 1962)
    (hs : 5323 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1962

theorem threshold_m1963 : epeakE 5326 1963 < (1 + (8 / 3) * (2 / 3) ^ 1963) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5326) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5326) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5326 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1962) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1963) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1964) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1963) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1963 {s : ℕ} (hs : 5326 ≤ s) :
    epeakE s 1963 < (1 + (8 / 3) * (2 / 3) ^ 1963) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1963

theorem dc_neg_of_ge_m1963 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1963)) / 16 + G / (64 * 3 ^ 1963))
        + epeakE s 1963)
    (hs : 5326 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1963

theorem threshold_m1964 : epeakE 5328 1964 < (1 + (8 / 3) * (2 / 3) ^ 1964) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5328) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5328) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5328 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1963) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1964) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1965) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1964) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1964 {s : ℕ} (hs : 5328 ≤ s) :
    epeakE s 1964 < (1 + (8 / 3) * (2 / 3) ^ 1964) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1964

theorem dc_neg_of_ge_m1964 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1964)) / 16 + G / (64 * 3 ^ 1964))
        + epeakE s 1964)
    (hs : 5328 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1964

theorem threshold_m1965 : epeakE 5331 1965 < (1 + (8 / 3) * (2 / 3) ^ 1965) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5331) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5331) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5331 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1964) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1965) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1966) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1965) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1965 {s : ℕ} (hs : 5331 ≤ s) :
    epeakE s 1965 < (1 + (8 / 3) * (2 / 3) ^ 1965) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1965

theorem dc_neg_of_ge_m1965 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1965)) / 16 + G / (64 * 3 ^ 1965))
        + epeakE s 1965)
    (hs : 5331 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1965

theorem threshold_m1966 : epeakE 5334 1966 < (1 + (8 / 3) * (2 / 3) ^ 1966) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5334) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5334) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5334 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1965) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1966) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1967) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1966) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1966 {s : ℕ} (hs : 5334 ≤ s) :
    epeakE s 1966 < (1 + (8 / 3) * (2 / 3) ^ 1966) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1966

theorem dc_neg_of_ge_m1966 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1966)) / 16 + G / (64 * 3 ^ 1966))
        + epeakE s 1966)
    (hs : 5334 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1966

theorem threshold_m1967 : epeakE 5336 1967 < (1 + (8 / 3) * (2 / 3) ^ 1967) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5336) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5336) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5336 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1966) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1967) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1968) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1967) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1967 {s : ℕ} (hs : 5336 ≤ s) :
    epeakE s 1967 < (1 + (8 / 3) * (2 / 3) ^ 1967) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1967

theorem dc_neg_of_ge_m1967 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1967)) / 16 + G / (64 * 3 ^ 1967))
        + epeakE s 1967)
    (hs : 5336 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1967

end CollatzConjecture.EPeakDcThresholdsExt245
