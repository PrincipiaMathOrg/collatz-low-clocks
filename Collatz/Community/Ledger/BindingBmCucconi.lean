import Mathlib

set_option maxRecDepth 10000

/-!
# Binding SplitMu510: BM/Cucconi/Lepage/AD/Huber/ST

Abstract exact-rational finite algebra for `c(s,A) = 25A - (549/100)s`,
`s = 8..25`, `A = 0..s`, `R = 1049/40`, binding set `B = {|c| <= R}`
(38 values), `g1` = `s <= 16` half, `g2` = `s >= 17` half (19+19).
Integer-scaled by 100. No Collatz instantiation, no census claim;
persistence/Gamma/coverage NOT established (coverage `lean-647421c29819`).
Placement convention: `<=` counts (g1-in-g2 `0..18` sum 171,
g2-in-g1 `1..19` sum 190; centred SS 570 both). Siegel-Tukey sums are stated for
both score conventions `|2r-39|` (361 each half) and `39-|2r-39|`
(380 each half). Cucconi `C = 1/26` is the standard normalized form;
`39/539 = (d^2+e^2)/(2 Var)` is stated separately.
-/

namespace CollatzConjecture.BindingBmCucconi

def c100 (s A : ℕ) : ℤ := 2500 * A - 549 * s

def pts : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]

def g1 : List ℤ := [-2441, -2137, -1892, -1588, -1284, -1039, -735, -490, -186, 59, 363, 608, 912, 1216, 1461, 1765, 2010, 2314, 2559]

def g2 : List ℤ := [-2382, -2078, -1833, -1529, -1225, -980, -676, -431, -127, 118, 422, 667, 971, 1275, 1520, 1824, 2069, 2373, 2618]

def C100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

theorem pts_complete :
    ((List.range 18).flatMap (fun i =>
      (List.range (i + 9)).map (fun A => (i + 8, A)))).filter
        (fun p => |c100 p.1 p.2| <= 2622) = pts := by decide

/-- Halves: explicit unsorted values (pts order), permutation to the
sorted lists `g1`/`g2`, pairwise sortedness. (mergeSort stated form
replaced: `decide` cannot reduce well-founded mergeSort.) -/
theorem halves :
    (pts.filter (fun p => p.1 <= 16)).map (fun p => c100 p.1 p.2) =
      [-1892, 608, -2441, 59, 2559, -490, 2010, -1039, 1461, -1588, 912,
        -2137, 363, -186, 2314, -735, 1765, -1284, 1216] ∧
    (pts.filter (fun p => 17 <= p.1)).map (fun p => c100 p.1 p.2) =
      [-1833, 667, -2382, 118, 2618, -431, 2069, -980, 1520, -1529, 971,
        -2078, 422, -127, 2373, -676, 1824, -1225, 1275] ∧
    List.Perm [-1892, 608, -2441, 59, 2559, -490, 2010, -1039, 1461, -1588, 912,
        -2137, 363, -186, 2314, -735, 1765, -1284, 1216] g1 ∧
    List.Perm [-1833, 667, -2382, 118, 2618, -431, 2069, -980, 1520, -1529, 971,
        -2078, 422, -127, 2373, -676, 1824, -1225, 1275] g2 ∧
    g1.length = 19 ∧ g2.length = 19 ∧
    g2 = g1.map (fun x => x + 59) ∧
    g1.Pairwise (· <= ·) ∧ g2.Pairwise (· <= ·) ∧
    C100.Pairwise (· <= ·) := by decide

/-- Placements with `<=` counts, both directions `1..19`. -/
theorem placements :
    g1.map (fun x => (g2.filter (fun y => y <= x)).length) =
      List.range' 0 19 ∧
    g2.map (fun y => (g1.filter (fun x => x <= y)).length) =
      List.range' 1 19 ∧
    (List.range' 0 19).sum = 171 ∧ (List.range' 1 19).sum = 190 ∧
    ((List.range' 0 19).map (fun r => ((r : ℤ) - 9) ^ 2)).sum = 570 ∧
    ((List.range' 1 19).map (fun r => ((r : ℤ) - 10) ^ 2)).sum = 570 := by
  decide

/-- Brunner-Munzel: phat, variance, t^2, Welch df (equal variances). -/
theorem brunner_munzel :
    (190 : ℚ) / (19 * 19) = 10 / 19 ∧
    (2 : ℚ) * (95 / 3) / (19 * 19 ^ 2) = 10 / 1083 ∧
    ((10 : ℚ) / 19 - 1 / 2) ^ 2 / (10 / 1083) = 3 / 40 ∧
    (2 : ℚ) * (95 / 3) / 18 = 95 / 27 := by norm_num

/-- Combined ranks: g1 odd, g2 even; Cucconi sums. -/
theorem cucconi_sums :
    g1.map (fun x => (C100.filter (fun y => y <= x)).length) =
      (List.range 19).map (fun i => 2 * i + 1) ∧
    g2.map (fun x => (C100.filter (fun y => y <= x)).length) =
      (List.range 19).map (fun i => 2 * i + 2) ∧
    ((List.range 19).map (fun i => (2 * i + 1) ^ 2)).sum = 9139 ∧
    ((List.range 19).map (fun i => (38 - 2 * i) ^ 2)).sum = 9880 := by
  decide

theorem cucconi_stats :
    (19 : ℚ) * 39 * 77 / 6 = 19019 / 2 ∧
    (19 : ℚ) * 19 * 39 * 77 * 315 / 180 = 7588581 / 4 ∧
    (-475 : ℚ) / 539 * (7588581 / 4) = -6687525 / 4 ∧
    ((9139 : ℚ) - 19019 / 2) ^ 2 / (7588581 / 4) = 39 / 539 ∧
    (39 : ℚ) / 539 / (1 + 475 / 539) = 1 / 26 := by norm_num

/-- Lepage: Wilcoxon W, its variance and squared z; Ansari-Bradley. -/
theorem lepage :
    ((List.range 19).map (fun i => 2 * i + 1)).sum = 361 ∧
    ((List.range 19).map (fun i => min (2 * i + 1) (38 - 2 * i))).sum = 190 ∧
    ((List.range 19).map (fun i => min (2 * i + 2) (37 - 2 * i))).sum = 190 := by
  decide

theorem lepage_stats :
    (19 : ℚ) * 19 * 39 / 12 = 4693 / 4 ∧
    ((361 : ℚ) - 19 * 39 / 2) ^ 2 / (4693 / 4) = 1 / 13 ∧
    (10830 : ℚ) / 37 = 10830 / 37 := by norm_num

def Mlist : List ℕ := [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19]

theorem ad_M :
    (List.range 37).map (fun j =>
      (g1.filter (fun x => x <= C100.getD j 0)).length) = Mlist := by decide

/-- Scholz-Stephens two-sample AD statistic, exact value and bounds. -/
theorem ad_value :
    (1 : ℚ) / 361 * ((List.range 37).map (fun j =>
      ((38 * (Mlist.getD j 0 : ℚ) - 19 * (j + 1)) ^ 2) /
        ((j + 1) * (37 - j)))).sum
      = 409741429887649 / 3172365552631275 ∧
    (1291 : ℚ) / 10000 < 409741429887649 / 3172365552631275 ∧
    (409741429887649 : ℚ) / 3172365552631275 < 1292 / 10000 := by
  norm_num [Mlist, List.range_succ]

/-- ECDF difference count-squares: `[1,0]` repeated, sum 19. -/
theorem ecdf_diff :
    ((List.range 37).map (fun j =>
      (2 * (Mlist.getD j 0 : ℤ) - (j + 1)) ^ 2)).sum = 19 := by decide

/-- Huber: median 177/200, MAD 1343/100, psi-sum zero at 649/600
with scale (3/2)*MAD, 30 unclipped. `u = (6*x - 649)/12087`. -/
theorem huber :
    C100.getD 18 0 + C100.getD 19 0 = 177 ∧
    (C100.map (fun x => max (-12087 : ℤ) (min 12087 (6 * x - 649)))).sum = 0 ∧
    (C100.filter (fun x => |6 * x - 649| < 12087)).length = 30 := by
  decide

/-- Biweight c=9/2, scale MAD: psi-sum sign at 217/200 and 109/100.
`u = n/D`, `D = 12087/2` scaled: sign of `sum n (D^2-n^2)^2`. -/
theorem biweight_signs :
    0 < (C100.map (fun x =>
      let n : ℤ := 2 * x - 217
      n * (12087 ^ 2 - n ^ 2) ^ 2)).sum ∧
    (C100.map (fun x =>
      let n : ℤ := 2 * x - 218
      n * (12087 ^ 2 - n ^ 2) ^ 2)).sum < 0 := by decide

/-- Siegel-Tukey both conventions; Mood above-median 9/10. -/
theorem st_mood :
    ((List.range 19).map (fun i => |2 * (2 * (i : ℤ) + 1) - 39|)).sum = 361 ∧
    ((List.range 19).map (fun i => |2 * (2 * (i : ℤ) + 2) - 39|)).sum = 361 ∧
    ((List.range 19).map (fun i => 39 - |2 * (2 * (i : ℤ) + 1) - 39|)).sum = 380 ∧
    ((List.range 19).map (fun i => 39 - |2 * (2 * (i : ℤ) + 2) - 39|)).sum = 380 ∧
    (g1.filter (fun x => 177 < 2 * x)).length = 9 ∧
    (g2.filter (fun x => 177 < 2 * x)).length = 10 := by decide

/-- Hodges-Lehmann: pairwise diffs (x100) median/mean 59,
quartiles -1588/1706 (=-397/25, 853/50), exactly 19 equal 59. -/
theorem hl :
    (g1.flatMap (fun a => g2.map (fun b => b - a))).sum = 59 * 361 ∧
    ((g1.flatMap (fun a => g2.map (fun b => b - a))).filter
      (fun d => d = 59)).length = 19 ∧
    ((g1.flatMap (fun a => g2.map (fun b => b - a))).filter
      (fun d => d < 59)).length = 171 ∧
    ((g1.flatMap (fun a => g2.map (fun b => b - a))).filter
      (fun d => d < -1588)).length = 83 ∧
    ((g1.flatMap (fun a => g2.map (fun b => b - a))).filter
      (fun d => d <= -1588)).length = 91 ∧
    ((g1.flatMap (fun a => g2.map (fun b => b - a))).filter
      (fun d => d < 1706)).length = 270 ∧
    ((g1.flatMap (fun a => g2.map (fun b => b - a))).filter
      (fun d => d <= 1706)).length = 278 := by decide

end CollatzConjecture.BindingBmCucconi
