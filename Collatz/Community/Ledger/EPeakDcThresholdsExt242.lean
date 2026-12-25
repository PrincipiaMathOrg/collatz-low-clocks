import Collatz.Community.Ledger.EPeakDcThresholdsExt235

/- [lean-e] dc sign thresholds m=1936..1943 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt235; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt242

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1936 : epeakE 5253 1936 < (1 + (8 / 3) * (2 / 3) ^ 1936) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5253) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5253) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5253 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1935) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1936) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1937) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1936) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1936 {s : ℕ} (hs : 5253 ≤ s) :
    epeakE s 1936 < (1 + (8 / 3) * (2 / 3) ^ 1936) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1936

theorem dc_neg_of_ge_m1936 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1936)) / 16 + G / (64 * 3 ^ 1936))
        + epeakE s 1936)
    (hs : 5253 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1936

theorem threshold_m1937 : epeakE 5255 1937 < (1 + (8 / 3) * (2 / 3) ^ 1937) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5255) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5255) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5255 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1936) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1937) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1938) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1937) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1937 {s : ℕ} (hs : 5255 ≤ s) :
    epeakE s 1937 < (1 + (8 / 3) * (2 / 3) ^ 1937) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1937

theorem dc_neg_of_ge_m1937 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1937)) / 16 + G / (64 * 3 ^ 1937))
        + epeakE s 1937)
    (hs : 5255 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1937

theorem threshold_m1938 : epeakE 5258 1938 < (1 + (8 / 3) * (2 / 3) ^ 1938) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5258) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5258) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5258 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1937) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1938) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1939) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1938) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1938 {s : ℕ} (hs : 5258 ≤ s) :
    epeakE s 1938 < (1 + (8 / 3) * (2 / 3) ^ 1938) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1938

theorem dc_neg_of_ge_m1938 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1938)) / 16 + G / (64 * 3 ^ 1938))
        + epeakE s 1938)
    (hs : 5258 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1938

theorem threshold_m1939 : epeakE 5261 1939 < (1 + (8 / 3) * (2 / 3) ^ 1939) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5261) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5261) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5261 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1938) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1939) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1940) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1939) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1939 {s : ℕ} (hs : 5261 ≤ s) :
    epeakE s 1939 < (1 + (8 / 3) * (2 / 3) ^ 1939) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1939

theorem dc_neg_of_ge_m1939 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1939)) / 16 + G / (64 * 3 ^ 1939))
        + epeakE s 1939)
    (hs : 5261 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1939

theorem threshold_m1940 : epeakE 5263 1940 < (1 + (8 / 3) * (2 / 3) ^ 1940) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5263) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5263) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5263 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1939) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1940) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1941) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1940) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1940 {s : ℕ} (hs : 5263 ≤ s) :
    epeakE s 1940 < (1 + (8 / 3) * (2 / 3) ^ 1940) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1940

theorem dc_neg_of_ge_m1940 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1940)) / 16 + G / (64 * 3 ^ 1940))
        + epeakE s 1940)
    (hs : 5263 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1940

theorem threshold_m1941 : epeakE 5266 1941 < (1 + (8 / 3) * (2 / 3) ^ 1941) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5266) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5266) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5266 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1940) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1941) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1942) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1941) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1941 {s : ℕ} (hs : 5266 ≤ s) :
    epeakE s 1941 < (1 + (8 / 3) * (2 / 3) ^ 1941) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1941

theorem dc_neg_of_ge_m1941 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1941)) / 16 + G / (64 * 3 ^ 1941))
        + epeakE s 1941)
    (hs : 5266 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1941

theorem threshold_m1942 : epeakE 5269 1942 < (1 + (8 / 3) * (2 / 3) ^ 1942) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5269) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5269) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5269 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1941) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1942) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1943) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1942) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1942 {s : ℕ} (hs : 5269 ≤ s) :
    epeakE s 1942 < (1 + (8 / 3) * (2 / 3) ^ 1942) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1942

theorem dc_neg_of_ge_m1942 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1942)) / 16 + G / (64 * 3 ^ 1942))
        + epeakE s 1942)
    (hs : 5269 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1942

theorem threshold_m1943 : epeakE 5271 1943 < (1 + (8 / 3) * (2 / 3) ^ 1943) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5271) = ((108 / 125 : ℝ) ^ 128) ^ 41 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5271) = ((2 / 3 : ℝ) ^ 128) ^ 41 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5271 + 2)) = ((2 : ℝ) ^ 128) ^ 41 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1942) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1943) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1944) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1943) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1943 {s : ℕ} (hs : 5271 ≤ s) :
    epeakE s 1943 < (1 + (8 / 3) * (2 / 3) ^ 1943) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1943

theorem dc_neg_of_ge_m1943 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1943)) / 16 + G / (64 * 3 ^ 1943))
        + epeakE s 1943)
    (hs : 5271 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1943

end CollatzConjecture.EPeakDcThresholdsExt242
