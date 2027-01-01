import Collatz.Community.Ledger.EPeakDcThresholdsExt239

/- [lean-e] dc sign thresholds m=1952..1959 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext240-243,245 held unlanded at claim time, imports landed Ext239 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt244

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1952 : epeakE 5296 1952 < (1 + (8 / 3) * (2 / 3) ^ 1952) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5296) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5296) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5296 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1951) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1952) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1953) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1952) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1952 {s : ℕ} (hs : 5296 ≤ s) :
    epeakE s 1952 < (1 + (8 / 3) * (2 / 3) ^ 1952) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1952

theorem dc_neg_of_ge_m1952 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1952)) / 16 + G / (64 * 3 ^ 1952))
        + epeakE s 1952)
    (hs : 5296 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1952

theorem threshold_m1953 : epeakE 5299 1953 < (1 + (8 / 3) * (2 / 3) ^ 1953) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5299) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5299) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5299 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1952) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1953) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1954) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1953) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1953 {s : ℕ} (hs : 5299 ≤ s) :
    epeakE s 1953 < (1 + (8 / 3) * (2 / 3) ^ 1953) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1953

theorem dc_neg_of_ge_m1953 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1953)) / 16 + G / (64 * 3 ^ 1953))
        + epeakE s 1953)
    (hs : 5299 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1953

theorem threshold_m1954 : epeakE 5301 1954 < (1 + (8 / 3) * (2 / 3) ^ 1954) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5301) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5301) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5301 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1953) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1954) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1955) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1954) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1954 {s : ℕ} (hs : 5301 ≤ s) :
    epeakE s 1954 < (1 + (8 / 3) * (2 / 3) ^ 1954) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1954

theorem dc_neg_of_ge_m1954 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1954)) / 16 + G / (64 * 3 ^ 1954))
        + epeakE s 1954)
    (hs : 5301 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1954

theorem threshold_m1955 : epeakE 5304 1955 < (1 + (8 / 3) * (2 / 3) ^ 1955) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5304) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5304) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5304 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1954) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1955) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1956) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1955) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1955 {s : ℕ} (hs : 5304 ≤ s) :
    epeakE s 1955 < (1 + (8 / 3) * (2 / 3) ^ 1955) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1955

theorem dc_neg_of_ge_m1955 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1955)) / 16 + G / (64 * 3 ^ 1955))
        + epeakE s 1955)
    (hs : 5304 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1955

theorem threshold_m1956 : epeakE 5307 1956 < (1 + (8 / 3) * (2 / 3) ^ 1956) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5307) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5307) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5307 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1955) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1956) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1957) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1956) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1956 {s : ℕ} (hs : 5307 ≤ s) :
    epeakE s 1956 < (1 + (8 / 3) * (2 / 3) ^ 1956) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1956

theorem dc_neg_of_ge_m1956 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1956)) / 16 + G / (64 * 3 ^ 1956))
        + epeakE s 1956)
    (hs : 5307 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1956

theorem threshold_m1957 : epeakE 5309 1957 < (1 + (8 / 3) * (2 / 3) ^ 1957) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5309) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5309) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5309 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1956) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1957) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1958) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1957) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1957 {s : ℕ} (hs : 5309 ≤ s) :
    epeakE s 1957 < (1 + (8 / 3) * (2 / 3) ^ 1957) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1957

theorem dc_neg_of_ge_m1957 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1957)) / 16 + G / (64 * 3 ^ 1957))
        + epeakE s 1957)
    (hs : 5309 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1957

theorem threshold_m1958 : epeakE 5312 1958 < (1 + (8 / 3) * (2 / 3) ^ 1958) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5312) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5312) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5312 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1957) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1958) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1959) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1958) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1958 {s : ℕ} (hs : 5312 ≤ s) :
    epeakE s 1958 < (1 + (8 / 3) * (2 / 3) ^ 1958) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1958

theorem dc_neg_of_ge_m1958 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1958)) / 16 + G / (64 * 3 ^ 1958))
        + epeakE s 1958)
    (hs : 5312 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1958

theorem threshold_m1959 : epeakE 5315 1959 < (1 + (8 / 3) * (2 / 3) ^ 1959) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5315) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5315) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5315 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1958) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1959) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1960) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1959) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1959 {s : ℕ} (hs : 5315 ≤ s) :
    epeakE s 1959 < (1 + (8 / 3) * (2 / 3) ^ 1959) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1959

theorem dc_neg_of_ge_m1959 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1959)) / 16 + G / (64 * 3 ^ 1959))
        + epeakE s 1959)
    (hs : 5315 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1959

end CollatzConjecture.EPeakDcThresholdsExt244
