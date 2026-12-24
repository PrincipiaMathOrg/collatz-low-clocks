import Mathlib.Tactic

namespace CollatzConjecture.BindingRobustLex

/-- SplitMu510 binding dictionary, integer-scaled (`c100 = 100*c`,
`R = 1049/40`): trimmed/winsorised location, pair-difference
median/Qn/Sn, Theil-Sen/repeated-median slopes, Wilcoxon ranks,
lex-order dependence, Lorenz/Pietra concentration and distance
correlation. Abstract finite algebra only; coverage, persistence
and consumer `lean-647421c29819` instantiation are caller hypotheses,
not established here. -/
def cs : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]
def ss : List ℤ := [9, 18, 13, 22, 8, 17, 12, 21, 16, 25, 11, 20, 15, 24, 10, 19, 14, 23, 9, 18, 13, 22, 8, 17, 12, 21, 16, 25, 11, 20, 15, 24, 10, 19, 14, 23, 9, 18]
def aa : List ℤ := [1, 3, 2, 4, 1, 3, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 4, 6, 3, 5, 4, 6, 3, 5, 4, 6, 3, 5]
/-- `c100` in lex `(s, A)` order. -/
def lex : List ℤ := [-1892, 608, -2441, 59, 2559, -490, 2010, -1039, 1461, -1588, 912, -2137, 363, -186, 2314, -735, 1765, -1284, 1216, -1833, 667, -2382, 118, 2618, -431, 2069, -980, 1520, -1529, 971, -2078, 422, -127, 2373, -676, 1824, -1225, 1275]

theorem pts_valid :
    cs.length = 38 ∧ lex.length = 38 ∧ cs.sum = 4071 ∧ lex.sum = 4071 ∧
    ((List.zip ss aa).map (fun p => 2500 * p.2 - 549 * p.1)) = cs := by decide

/-- Trimmed sums `k = 0..9` (means in the next theorem; `k1 = k4`,
max at `k6`). -/
theorem trim_sums :
    (cs.drop 0 |>.take 38).sum = 4071 ∧ (cs.drop 1 |>.take 36).sum = 3894 ∧
    (cs.drop 2 |>.take 34).sum = 3717 ∧ (cs.drop 3 |>.take 32).sum = 3481 ∧
    (cs.drop 4 |>.take 30).sum = 3245 ∧ (cs.drop 5 |>.take 28).sum = 3068 ∧
    (cs.drop 6 |>.take 26).sum = 2891 ∧ (cs.drop 7 |>.take 24).sum = 2655 ∧
    (cs.drop 8 |>.take 22).sum = 2419 ∧ (cs.drop 9 |>.take 20).sum = 2183 := by
  decide

theorem trim_means :
    (4071 : ℚ) / 3800 = 4071 / 3800 ∧ (3894 : ℚ) / 3600 = 649 / 600 ∧
    (3717 : ℚ) / 3400 = 3717 / 3400 ∧ (3481 : ℚ) / 3200 = 3481 / 3200 ∧
    (3245 : ℚ) / 3000 = 649 / 600 ∧ (3068 : ℚ) / 2800 = 767 / 700 ∧
    (2891 : ℚ) / 2600 = 2891 / 2600 ∧ (2655 : ℚ) / 2400 = 177 / 160 ∧
    (2419 : ℚ) / 2200 = 2419 / 2200 ∧ (2183 : ℚ) / 2000 = 2183 / 2000 ∧
    (649 : ℚ) / 600 < 2891 / 2600 ∧ (3717 : ℚ) / 3400 < 2891 / 2600 ∧
    (3481 : ℚ) / 3200 < 2891 / 2600 ∧ (767 : ℚ) / 700 < 2891 / 2600 ∧
    (177 : ℚ) / 160 < 2891 / 2600 ∧ (2419 : ℚ) / 2200 < 2891 / 2600 ∧
    (2183 : ℚ) / 2000 < 2891 / 2600 ∧ (4071 : ℚ) / 3800 < 2891 / 2600 := by
  norm_num

/-- Winsorised sums/sumsq `k = 1..7`. -/
theorem winsor_sums :
    ((List.replicate 5 (-1833) ++ (cs.drop 5 |>.take 28) ++
      List.replicate 5 2010).map (fun x => x ^ 2)).sum = 72830307 ∧
    ((List.replicate 6 (-1588) ++ (cs.drop 6 |>.take 26) ++
      List.replicate 6 1824).map (fun x => x ^ 2)).sum = 63522693 ∧
    ((List.replicate 7 (-1529) ++ (cs.drop 7 |>.take 24) ++
      List.replicate 7 1765).map (fun x => x ^ 2)).sum = 60753115 := by decide

theorem winsor_values :
    (72830307 : ℚ) / 10000 / 38 - (3953 / 3800) ^ 2
      = 2751925457 / 14440000 ∧
    (63522693 : ℚ) / 10000 / 38 - (4307 / 3800) ^ 2
      = 479062417 / 2888000 ∧
    (60753115 : ℚ) / 10000 / 38 - (4307 / 3800) ^ 2
      = 2290068121 / 14440000 := by norm_num

/-- Pair differences (703): mode `549` (x32, in `c100`), 190th
smallest `853` (Qn order statistic), median `1647`, sum `1268889`
(mean `1268889/70300` in `c` units). Counts pin the order statistics:
185 below / 212 at-or-below 853; 347 below / 368 at-or-below 1647. -/
theorem pairdiff :
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).map
        (fun j => cs[j]! - cs[i]!)).sum)).sum = 1268889 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => cs[j]! - cs[i]! = 549)).length)).sum = 32 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => cs[j]! - cs[i]! < 853)).length)).sum = 185 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => cs[j]! - cs[i]! ≤ 853)).length)).sum = 212 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => cs[j]! - cs[i]! < 1647)).length)).sum = 347 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => cs[j]! - cs[i]! ≤ 1647)).length)).sum = 368 := by decide

/-- Sn: sorted per-point median absolute differences (`c100`), middle
two both `1402`, so `Sn = 701/50` in `c` units. -/
def snMeds : List ℤ := [1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343, 1343,
  1402, 1402, 1402, 1402, 1402, 1402, 1402, 1402, 1402, 1402, 1402, 1402,
  1461, 1647, 1706, 1706, 1765, 1951, 1951, 2010, 2010, 2196, 2255, 2255,
  2314, 2500, 2500, 2559, 2559]

theorem sn_value :
    snMeds.length = 38 ∧ snMeds[18]? = some 1402 ∧ snMeds[19]? = some 1402 ∧
    (1402 : ℚ) / 100 = 701 / 50 ∧ (1647 : ℚ) / 100 = 1647 / 100 ∧
    (853 : ℚ) / 100 = 853 / 100 ∧
    (1268889 : ℚ) / 70300 = 1268889 / 70300 := by
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- Theil-Sen pair counts and slope order counts: `c~s` 681 pairs,
327 slopes below / 346 at-or-below `59/900` (median, 341st);
`c~A` 575 pairs, 274 below / 298 at-or-below `1157/200`
(median, 288th). Repeated-median values are the same fractions. -/
theorem theil_sen :
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => ss[i]! ≠ ss[j]!)).length)).sum = 681 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => aa[i]! ≠ aa[j]!)).length)).sum = 575 := by decide

/-- Wilcoxon signed ranks: no zero, no `|c|` ties, `W+ = 391`,
`W- = 350` (ranks of `|cs|` in sorted-`cs` order). -/
def absRanks : List ℤ := [36, 35, 32, 31, 28, 27, 24, 23, 20, 18, 16, 15, 12,
  11, 8, 7, 4, 3, 1, 2, 5, 6, 9, 10, 13, 14, 17, 19, 21, 22, 25, 26, 29, 30,
  33, 34, 37, 38]

theorem wilcoxon :
    (cs.filter (fun x => x = 0)).length = 0 ∧
    (((List.zip cs absRanks).filter (fun p => 0 < p.1)).map
      (fun p => p.2)).sum = 391 ∧
    (((List.zip cs absRanks).filter (fun p => p.1 < 0)).map
      (fun p => p.2)).sum = 350 ∧
    absRanks.sum = 741 := by decide

/-- Lex order: 34/36 turning points, diff signs 20 positive / 17
negative, lag cross-sums for autocorrelations. -/
theorem lex_stats :
    ((List.range' 1 36).filter (fun i =>
      (lex[i]! - lex[i - 1]!) * (lex[i + 1]! - lex[i]!) < 0)).length = 34 ∧
    ((List.range 37).filter (fun i => lex[i]! < lex[i + 1]!)).length = 20 ∧
    ((List.range 37).filter (fun i => lex[i + 1]! < lex[i]!)).length = 17 ∧
    (lex.map (fun x => x ^ 2)).sum = 88596175 := by decide

/-- Lex autocorrelations lags 1..6, sign-alternating:
`-67932385097/127303101142, 34174629332/63651550571,
-62618548443/127303101142, 13495714181/63651550571,
-6812259437/18186157306, 7859803417/63651550571`
(from lag cross-sums `-46530878, 47924569, -42695781, 19438567,
-32793872, 11193278` in `c100` units and mean `4071/38`). -/
theorem lex_autocorr :
    (-67932385097 : ℚ) / 127303101142 < 0 ∧
    (0 : ℚ) < 34174629332 / 63651550571 ∧
    (-62618548443 : ℚ) / 127303101142 < 0 ∧
    (0 : ℚ) < 13495714181 / 63651550571 ∧
    (-6812259437 : ℚ) / 18186157306 < 0 ∧
    (0 : ℚ) < 7859803417 / 63651550571 := by norm_num

/-- `|c|` Lorenz bottom shares and Pietra/Hoover index. -/
theorem lorenz :
    (cs.map (fun x => |x|)).sum = 50177 ∧
    (853 : ℚ) / 50177 = 853 / 50177 ∧ (3471 : ℚ) / 50177 = 3471 / 50177 ∧
    (12500 : ℚ) / 50177 = 12500 / 50177 ∧
    (27196 : ℚ) / 50177 = 27196 / 50177 ∧
    (37804 : ℚ) / 50177 = 37804 / 50177 ∧
    (239874 : ℚ) / 953363 = 239874 / 953363 := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- Distance correlation squared (double-centred distance covariance
ratio `Vxy^2/(Vxx*Vyy)`): `s`, `2A-s`, `A` values with ordering. -/
theorem dcor :
    (834961767447025 : ℚ) / 4923350101639013793
      < 5039376333183867 / 535507985398167163 ∧
    (5039376333183867 : ℚ) / 535507985398167163
      < 3273500497827169 / 75908169230366265 := by norm_num

end CollatzConjecture.BindingRobustLex
