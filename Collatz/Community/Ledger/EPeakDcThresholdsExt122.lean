import Collatz.Community.Ledger.EPeakDcThresholdsExt121

/- [lean-e] dc sign thresholds m=976..983 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt122

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m976 : epeakE 2651 976 < (1 + (8 / 3) * (2 / 3) ^ 976) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2651) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2651) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2651 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 975) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 976) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 977) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 976) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m976 {s : ℕ} (hs : 2651 ≤ s) :
    epeakE s 976 < (1 + (8 / 3) * (2 / 3) ^ 976) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m976

theorem dc_neg_of_ge_m976 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 976)) / 16 + G / (64 * 3 ^ 976))
        + epeakE s 976)
    (hs : 2651 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m976

theorem threshold_m977 : epeakE 2654 977 < (1 + (8 / 3) * (2 / 3) ^ 977) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2654) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2654) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2654 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 976) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 977) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 978) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 977) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m977 {s : ℕ} (hs : 2654 ≤ s) :
    epeakE s 977 < (1 + (8 / 3) * (2 / 3) ^ 977) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m977

theorem dc_neg_of_ge_m977 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 977)) / 16 + G / (64 * 3 ^ 977))
        + epeakE s 977)
    (hs : 2654 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m977

theorem threshold_m978 : epeakE 2657 978 < (1 + (8 / 3) * (2 / 3) ^ 978) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2657) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2657) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2657 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 977) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 978) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 979) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 978) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m978 {s : ℕ} (hs : 2657 ≤ s) :
    epeakE s 978 < (1 + (8 / 3) * (2 / 3) ^ 978) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m978

theorem dc_neg_of_ge_m978 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 978)) / 16 + G / (64 * 3 ^ 978))
        + epeakE s 978)
    (hs : 2657 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m978

theorem threshold_m979 : epeakE 2659 979 < (1 + (8 / 3) * (2 / 3) ^ 979) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2659) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2659) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2659 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 978) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 979) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 980) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 979) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m979 {s : ℕ} (hs : 2659 ≤ s) :
    epeakE s 979 < (1 + (8 / 3) * (2 / 3) ^ 979) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m979

theorem dc_neg_of_ge_m979 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 979)) / 16 + G / (64 * 3 ^ 979))
        + epeakE s 979)
    (hs : 2659 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m979

theorem threshold_m980 : epeakE 2662 980 < (1 + (8 / 3) * (2 / 3) ^ 980) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2662) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2662) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2662 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 979) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 980) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 981) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 980) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m980 {s : ℕ} (hs : 2662 ≤ s) :
    epeakE s 980 < (1 + (8 / 3) * (2 / 3) ^ 980) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m980

theorem dc_neg_of_ge_m980 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 980)) / 16 + G / (64 * 3 ^ 980))
        + epeakE s 980)
    (hs : 2662 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m980

theorem threshold_m981 : epeakE 2665 981 < (1 + (8 / 3) * (2 / 3) ^ 981) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2665) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2665) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2665 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 980) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 981) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 982) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 981) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m981 {s : ℕ} (hs : 2665 ≤ s) :
    epeakE s 981 < (1 + (8 / 3) * (2 / 3) ^ 981) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m981

theorem dc_neg_of_ge_m981 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 981)) / 16 + G / (64 * 3 ^ 981))
        + epeakE s 981)
    (hs : 2665 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m981

theorem threshold_m982 : epeakE 2668 982 < (1 + (8 / 3) * (2 / 3) ^ 982) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2668) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2668) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2668 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 981) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 982) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 983) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 982) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m982 {s : ℕ} (hs : 2668 ≤ s) :
    epeakE s 982 < (1 + (8 / 3) * (2 / 3) ^ 982) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m982

theorem dc_neg_of_ge_m982 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 982)) / 16 + G / (64 * 3 ^ 982))
        + epeakE s 982)
    (hs : 2668 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m982

theorem threshold_m983 : epeakE 2670 983 < (1 + (8 / 3) * (2 / 3) ^ 983) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2670) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2670) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2670 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 982) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 983) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 984) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 983) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m983 {s : ℕ} (hs : 2670 ≤ s) :
    epeakE s 983 < (1 + (8 / 3) * (2 / 3) ^ 983) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m983

theorem dc_neg_of_ge_m983 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 983)) / 16 + G / (64 * 3 ^ 983))
        + epeakE s 983)
    (hs : 2670 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m983

end CollatzConjecture.EPeakDcThresholdsExt122
