import Mathlib

set_option maxRecDepth 10000

/-!
# Binding SplitMu510: gap alternation / L-moments / design / NN / KDE

Abstract exact-rational finite algebra for `c(s,A) = 25A - (549/100)s`,
`s = 8..25`, `A = 0..s`, `R = 1049/40`, binding set (38 values),
`C` sorted. Integer-scaled by 100 (`C100`, gaps in 1/100 units).
No Collatz instantiation, no census claim; persistence/Gamma/coverage
NOT established (coverage `lean-647421c29819`).
Covering numbers are certified by explicit centre lists (cover) and
explicit packing lists (pairwise distance `> 2r`), both checked by
`decide`; centres are in 1/200 units.
-/

namespace CollatzConjecture.BindingGapAlternationCore

def c100 (s A : ℕ) : ℤ := 2500 * A - 549 * s

def pts : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]

def C100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

def gaps : List ℤ := [59, 245, 59, 186, 59, 245, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 245, 59, 186, 59, 245, 59, 186, 59, 245, 59, 186, 59]

theorem pts_complete :
    ((List.range 18).flatMap (fun i =>
      (List.range (i + 9)).map (fun A => (i + 8, A)))).filter
        (fun p => |c100 p.1 p.2| <= 2622) = pts ∧
    List.Perm (pts.map (fun p => c100 p.1 p.2)) C100 ∧
    C100.Pairwise (· <= ·) ∧ C100.length = 38 := by decide

/-- Gap trichotomy/alternation: counts 19/10/8, even gaps 59,
odd gaps 245 or 186, pairs of width 59. -/
theorem gap_structure :
    (List.range 37).map (fun i => C100.getD (i + 1) 0 - C100.getD i 0) = gaps ∧
    (gaps.filter (fun g => g = 59)).length = 19 ∧
    (gaps.filter (fun g => g = 245)).length = 10 ∧
    (gaps.filter (fun g => g = 186)).length = 8 ∧
    ((List.range 19).map (fun j => gaps.getD (2 * j) 0)).all (fun g => decide (g = 59)) = true ∧
    ((List.range 18).map (fun j => gaps.getD (2 * j + 1) 0)).all
      (fun g => decide (g = 245 ∨ g = 186)) = true ∧
    ((List.range 19).map (fun j =>
      C100.getD (2 * j + 1) 0 - C100.getD (2 * j) 0)).all (fun g => decide (g = 59)) = true ∧
    gaps.sum = 5059 := by decide

/-- Gap mean/harmonic/variance and lag-1 correlation (squared + sign). -/
theorem gap_stats :
    (5059 : ℚ) / 3700 = 5059 / 3700 ∧
    (19 : ℚ) / 59 + 10 / 245 + 8 / 186 = 109121 / 268863 ∧
    (37 : ℚ) / (109121 / 268863) / 100 = 9947931 / 10912100 ∧
    (19 * (59 : ℚ) ^ 2 + 10 * 245 ^ 2 + 8 * 186 ^ 2) / 37 -
      (5059 / 37) ^ 2 = 9303328 / 1369 ∧
    (9303328 : ℚ) / 1369 / 10000 = 581458 / 855625 ∧
    (516961 : ℚ) ^ 2 / 551771 ^ 2 = 267248675521 / 304451236441 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem gap_lag1_sums :
    ((List.range 36).map (fun i => gaps.getD i 0)).sum = 5000 ∧
    ((List.range 36).map (fun i => gaps.getD (i + 1) 0)).sum = 5000 ∧
    ((List.range 36).map (fun i =>
      gaps.getD i 0 * gaps.getD (i + 1) 0)).sum = 464684 ∧
    (gaps.filter (fun g => 5059 < 37 * g)).length = 18 ∧
    (gaps.filter (fun g => 37 * g < 5059)).length = 19 ∧
    ((List.range 37).map (fun i =>
      decide (5059 < 37 * gaps.getD i 0) == decide (i % 2 = 1))).all
        (fun b => b) = true := by decide

/-- PWM numerators (binomial weights), then L-moments. -/
theorem pwm_sums :
    ((List.range 38).map (fun i => C100.getD i 0)).sum = 4071 ∧
    ((List.range 38).map (fun i => Int.ofNat i * C100.getD i 0)).sum = 709758 ∧
    ((List.range 38).map (fun i =>
      ((i * (i - 1) / 2 : ℕ) : ℤ) * C100.getD i 0)).sum = 12316919 ∧
    ((List.range 38).map (fun i =>
      ((i * (i - 1) * (i - 2) / 6 : ℕ) : ℤ) * C100.getD i 0)).sum =
      127685391 := by decide

theorem l_moments :
    (4071 : ℚ) / 3800 = 4071 / 3800 ∧
    2 * ((709758 : ℚ) / 140600) - 4071 / 3800 = 1268889 / 140600 ∧
    6 * ((12316919 : ℚ) / 2530800) - 6 * ((709758 : ℚ) / 140600) + 4071 / 3800 =
      -1711 / 105450 ∧
    20 * ((127685391 : ℚ) / 29526000) - 30 * ((12316919 : ℚ) / 2530800) +
      12 * ((709758 : ℚ) / 140600) - 4071 / 3800 = -12767 / 1476300 ∧
    (-1711 : ℚ) / 105450 / (1268889 / 140600) = -6844 / 3806667 ∧
    (-12767 : ℚ) / 1476300 / (1268889 / 140600) = -25534 / 26646669 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Gini coefficients via weighted sorted sums. -/
theorem gini_sums :
    ((List.range 38).map (fun i =>
      (2 * Int.ofNat i - 37) * [59, 118, 127, 186, 363, 422, 431, 490, 608, 667,
        676, 735, 912, 971, 980, 1039, 1216, 1225, 1275, 1284, 1461, 1520,
        1529, 1588, 1765, 1824, 1833, 1892, 2010, 2069, 2078, 2137, 2314,
        2373, 2382, 2441, 2559, 2618].getD i 0)).sum = 638173 ∧
    ((List.range 38).map (fun i =>
      (2 * Int.ofNat i - 37) * (C100.getD i 0 + 2441))).sum = 1268889 := by
  decide

theorem gini_values :
    (638173 : ℚ) / (38 * 50177) = 638173 / 1906726 ∧
    (1268889 : ℚ) / (38 * 96829) = 1268889 / 3679502 := by
  refine ⟨?_, ?_⟩ <;> norm_num

/-- Design marginal sums over pts. -/
theorem design_sums :
    (pts.map (fun p => (p.1 : ℤ))).sum = 621 ∧
    (pts.map (fun p => (p.2 : ℤ))).sum = 138 ∧
    (pts.map (fun p => (p.1 : ℤ) ^ 2)).sum = 11175 ∧
    (pts.map (fun p => (p.2 : ℤ) ^ 2)).sum = 568 ∧
    C100.sum = 4071 ∧ (C100.map (fun c => c ^ 2)).sum = 88596175 ∧
    (pts.map (fun p => (p.1 : ℤ) * p.2)).sum = 2488 ∧
    (pts.map (fun p => (p.1 : ℤ) * c100 p.1 p.2)).sum = 84925 ∧
    (pts.map (fun p => (p.2 : ℤ) * c100 p.1 p.2)).sum = 54088 ∧
    ((List.range' 8 18).map (fun s =>
      (pts.filter (fun p => p.1 = s)).length)) =
      [2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2] ∧
    ((List.range' 1 6).map (fun a =>
      (pts.filter (fun p => p.2 = a)).length)) = [2, 6, 10, 9, 8, 3] := by
  decide

theorem design_stats :
    (621 : ℚ) / 38 = 621 / 38 ∧
    (11175 : ℚ) / 38 - (621 / 38) ^ 2 = 39009 / 1444 ∧
    (84925 : ℚ) / (38 * 100) - (621 / 38) * (4071 / 3800) = 699059 / 144400 ∧
    (138 : ℚ) / 38 = 69 / 19 ∧
    (568 : ℚ) / 38 - (69 / 19) ^ 2 = 635 / 361 ∧
    (54088 : ℚ) / (38 * 100) - (69 / 19) * (4071 / 3800) = 746773 / 72200 ∧
    (2488 : ℚ) / 38 - (621 / 38) * (69 / 19) = 4423 / 722 ∧
    (88596175 : ℚ) / (38 * 10000) - (4071 / 3800) ^ 2 =
      3350081609 / 14440000 ∧
    (699059 : ℚ) ^ 2 / 144400 ^ 2 /
      ((39009 / 1444) * (3350081609 / 14440000)) =
      488683485481 / 130683333485481 ∧
    (746773 : ℚ) ^ 2 / 72200 ^ 2 /
      ((635 / 361) * (3350081609 / 14440000)) =
      557669913529 / 2127301821715 ∧
    (4423 : ℚ) ^ 2 / 722 ^ 2 / ((39009 / 1444) * (635 / 361)) =
      19562929 / 24770715 ∧
    (78 : ℚ) / 100 < 19562929 / 24770715 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Every nearest-neighbour distance is 59 (1/100 units). -/
theorem nn_distance :
    ((List.range 38).map (fun i =>
      ((List.range 38).filter (fun j => j ≠ i)).map (fun j =>
        |C100.getD i 0 - C100.getD j 0|))).all
      (fun ds => ds.all (fun d => decide (59 <= d)) &&
        ds.any (fun d => decide (d = 59))) = true := by
  decide

/-- Covering certificates: centres (1/200 units) cover C100 (x2),
packing points pairwise `> 2r`. Radii in 1/100 units. -/
def covers (centres : List ℤ) (r : ℤ) : Bool :=
  C100.all (fun c => centres.any (fun z => decide (|2 * c - z| <= 2 * r)))

abbrev packing (pack : List ℤ) (r : ℤ) : Prop :=
  pack.Pairwise (fun a b => 2 * r < |a - b|)

theorem cover_59 :
    covers [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313,
      177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177] 59 = true ∧
    packing [-2441, -2137, -1892, -1588, -1284, -1039, -735, -490, -186,
      59, 363, 608, 912, 1216, 1461, 1765, 2010, 2314, 2559] 59 := by
  decide

theorem cover_100 :
    covers [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313,
      177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177] 100 = true ∧
    packing [-2441, -2137, -1892, -1588, -1284, -1039, -735, -490, -186,
      59, 363, 608, 912, 1216, 1461, 1765, 2010, 2314, 2559] 100 := by
  decide

theorem cover_125 :
    covers [-4823, -4029, -3421, -2813, -2205, -1225, -617, -9, 971, 1579,
      2187, 2795, 3775, 4383, 4991] 125 = true ∧
    packing [-2441, -2137, -1833, -1529, -1225, -735, -431, -127, 363,
      667, 971, 1275, 1765, 2069, 2373] 125 := by decide

theorem cover_150 :
    covers [-4823, -4029, -3421, -2813, -2205, -1225, -617, -9, 971, 1579,
      2187, 2795, 3775, 4383, 4991] 150 = true ∧
    packing [-2441, -2137, -1833, -1529, -1225, -735, -431, -127, 363,
      667, 971, 1275, 1765, 2069, 2373] 150 := by decide

theorem cover_200 :
    covers [-4519, -3421, -2264, -1166, -68, 1030, 2187, 3285, 4383,
      5177] 200 = true ∧
    packing [-2441, -1892, -1284, -735, -186, 363, 912, 1461, 2010,
      2559] 200 := by decide

theorem cover_250 :
    covers [-4519, -3421, -2264, -1166, -68, 1030, 2187, 3285, 4383,
      5177] 250 = true ∧
    packing [-2441, -1892, -1284, -735, -186, 363, 912, 1461, 2010,
      2559] 250 := by decide

theorem cover_300 :
    covers [-4333, -3117, -1901, -431, 785, 2373, 3589, 4932] 300 = true ∧
    packing [-2441, -1833, -1225, -490, 118, 912, 1520, 2314] 300 := by
  decide

theorem cover_500 :
    covers [-3970, -1715, 481, 2736, 4628] 500 = true ∧
    packing [-2441, -1284, -186, 912, 2010] 500 := by decide

/-- Triangular KDE integer sums: at x=0 (h=200,500,1000 in 1/100
units) sums 310/1804/7255; at x=177/200 and x=4071/3800 equal
341/1843/7353 (x scaled by 38 resp. 2 in the decide forms below). -/
theorem kde_sums :
    (C100.map (fun c => max 0 (200 - |c|))).sum = 310 ∧
    (C100.map (fun c => max 0 (500 - |c|))).sum = 1804 ∧
    (C100.map (fun c => max 0 (1000 - |c|))).sum = 7255 ∧
    (C100.map (fun c => max 0 (400 - |2 * c - 177|))).sum = 682 ∧
    (C100.map (fun c => max 0 (1000 - |2 * c - 177|))).sum = 3686 ∧
    (C100.map (fun c => max 0 (2000 - |2 * c - 177|))).sum = 14706 ∧
    (C100.map (fun c => max 0 (7600 - |38 * c - 4071|))).sum = 12958 ∧
    (C100.map (fun c => max 0 (19000 - |38 * c - 4071|))).sum = 70034 ∧
    (C100.map (fun c => max 0 (38000 - |38 * c - 4071|))).sum = 279414 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem kde_values :
    (310 : ℚ) / (38 * 2 * 200) = 31 / 1520 ∧
    (1804 : ℚ) / (38 * 5 * 500) = 451 / 23750 ∧
    (7255 : ℚ) / (38 * 10 * 1000) = 1451 / 76000 ∧
    (341 : ℚ) / (38 * 2 * 200) = 341 / 15200 ∧
    (1843 : ℚ) / (38 * 5 * 500) = 97 / 5000 ∧
    (7353 : ℚ) / (38 * 10 * 1000) = 387 / 20000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end CollatzConjecture.BindingGapAlternationCore
