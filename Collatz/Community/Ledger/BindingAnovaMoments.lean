import Mathlib.Tactic

namespace CollatzConjecture.BindingAnovaMoments

/-- SplitMu510 binding dictionary, integer-scaled (`c100 = 100*c`,
`R = 1049/40`): ANOVA decomposition, tails/bins, sorted-order
transitions, `d = s-A` strata and centred moments. Abstract finite
algebra only; coverage, persistence and consumer `lean-647421c29819`
instantiation are caller hypotheses, not established here. -/
def cs : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

/-- Twice the pair means `pm[k] = (C[2k]+C[2k+1])/2`, in `1/200` units. -/
def pm2 : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921,
  -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

/-- The `(s, A)` pairs in sorted-`c` order. -/
def ss : List ℤ := [9, 18, 13, 22, 8, 17, 12, 21, 16, 25, 11, 20, 15, 24, 10, 19, 14, 23, 9, 18, 13, 22, 8, 17, 12, 21, 16, 25, 11, 20, 15, 24, 10, 19, 14, 23, 9, 18]
def aa : List ℤ := [1, 3, 2, 4, 1, 3, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 4, 6, 3, 5, 4, 6, 3, 5, 4, 6, 3, 5]

theorem pts_valid :
    cs.length = 38 ∧ pm2.length = 19 ∧
    ((List.zip ss aa).map (fun p => 2500 * p.2 - 549 * p.1)) = cs ∧
    cs.sum = 4071 ∧ pm2.sum = 4071 := by decide

/-- ANOVA: total SS `3350081609/380000` = within `66139/20000`
(each of 19 pairs has gap `59/100`, contributing `3481/20000`)
+ between `418603121/47500`; `1/3000 < within/total < 1/2500`;
`sum pm^2 = 177126211/40000`, `sum c^2 = 3543847/400`;
above-mean counts 9/19 (`pm`) and 19/38 (`C`), mean `4071/3800`. -/
theorem anova :
    (3350081609 : ℚ) / 380000 = 66139 / 20000 + 418603121 / 47500 ∧
    (19 : ℚ) * (3481 / 20000) = 66139 / 20000 ∧
    (1 : ℚ) / 3000 < (66139 / 20000) / (3350081609 / 380000) ∧
    (66139 / 20000 : ℚ) / (3350081609 / 380000) < 1 / 2500 ∧
    (3543847 : ℚ) / 400 - 38 * (4071 / 3800) ^ 2 = 3350081609 / 380000 ∧
    (177126211 : ℚ) / 40000 - 19 * (4071 / 3800) ^ 2 = 418603121 / 95000 := by
  norm_num

theorem sums_above_mean :
    (pm2.map (fun x => x ^ 2)).sum = 177126211 ∧
    (cs.map (fun x => x ^ 2)).sum = 88596175 ∧
    (pm2.filter (fun x => 215 ≤ x)).length = 9 ∧
    (cs.filter (fun x => 108 ≤ x)).length = 19 := by decide

/-- Tails at `0, R/4, R/2, 3R/4` (upper 20,15,10,6; lower 18,14,8,4,
in `c100` integer thresholds 0, 656, 1312, 1969) and 8 equal bins
on `[-R, R]` with counts 4,4,6,4,5,5,4,6. -/
theorem tails_bins :
    (cs.filter (fun x => 0 < x)).length = 20 ∧
    (cs.filter (fun x => x < 0)).length = 18 ∧
    (cs.filter (fun x => 656 ≤ x)).length = 15 ∧
    (cs.filter (fun x => x ≤ -656)).length = 14 ∧
    (cs.filter (fun x => 1312 ≤ x)).length = 10 ∧
    (cs.filter (fun x => x ≤ -1312)).length = 8 ∧
    (cs.filter (fun x => 1969 ≤ x)).length = 6 ∧
    (cs.filter (fun x => x ≤ -1969)).length = 4 ∧
    (cs.filter (fun x => x ≤ -1967)).length = 4 ∧
    (cs.filter (fun x => -1966 ≤ x ∧ x ≤ -1312)).length = 4 ∧
    (cs.filter (fun x => -1311 ≤ x ∧ x ≤ -656)).length = 6 ∧
    (cs.filter (fun x => -655 ≤ x ∧ x ≤ -1)).length = 4 ∧
    (cs.filter (fun x => 0 ≤ x ∧ x ≤ 655)).length = 5 ∧
    (cs.filter (fun x => 656 ≤ x ∧ x ≤ 1311)).length = 5 ∧
    (cs.filter (fun x => 1312 ≤ x ∧ x ≤ 1966)).length = 4 ∧
    (cs.filter (fun x => 1967 ≤ x)).length = 6 := by decide

/-- Sorted-order `(ds, dA)` transitions: exactly `(9,2)` x19,
`(-5,-1)` x10, `(-14,-3)` x8, with `c`-gaps `59/100, 49/20, 93/50`. -/
theorem transitions :
    ((List.zip (List.zipWith (· - ·) ss.tail ss)
      (List.zipWith (· - ·) aa.tail aa)).filter
        (fun p => p = (9, 2))).length = 19 ∧
    ((List.zip (List.zipWith (· - ·) ss.tail ss)
      (List.zipWith (· - ·) aa.tail aa)).filter
        (fun p => p = (-5, -1))).length = 10 ∧
    ((List.zip (List.zipWith (· - ·) ss.tail ss)
      (List.zipWith (· - ·) aa.tail aa)).filter
        (fun p => p = (-14, -3))).length = 8 ∧
    (2500 * 2 - 549 * 9 : ℤ) = 59 ∧
    (2500 * (-1) - 549 * (-5) : ℤ) = 245 ∧
    (2500 * (-3) - 549 * (-14) : ℤ) = 186 := by decide

/-- `d = s - A` strata for `d = 6..20`: `(count, sum c100)`. -/
theorem d_strata :
    (List.range' 6 15).map (fun d =>
      (((List.zip ss aa).filter (fun p => p.1 - p.2 = (d : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.1 - p.2 = (d : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
    [(2, 3167), (3, 177), (3, -1470), (2, -127), (3, 1089), (3, -558),
     (2, 481), (3, 2001), (3, 354), (3, -1293), (2, -9), (3, 1266),
     (3, -381), (2, 599), (1, -1225)] := by decide

/-- Distinct sorted `A/s` ratios as `(num, den)` pairs. -/
def ratios : List (ℤ × ℤ) := [(1, 9), (1, 8), (2, 13), (1, 6), (3, 17),
  (2, 11), (3, 16), (4, 21), (1, 5), (5, 24), (4, 19), (3, 14), (5, 23),
  (2, 9), (5, 22), (3, 13), (4, 17), (5, 21), (6, 25), (1, 4), (6, 23),
  (5, 19), (4, 15), (3, 11), (5, 18), (2, 7), (3, 10), (1, 3)]

/-- Every `A/s` lies in `[1/9, 1/3]` (cross-multiplied), every ratio
is in the sorted list (cross-multiplied membership), consecutive
sorted-ratio gaps are `≤ 1/30` (cross-multiplied
`30*(c*b - a*d) ≤ b*d`), and the last gap `1/3 - 3/10 = 1/30`. -/
theorem ratio_bounds :
    ((List.zip ss aa).all (fun p => decide (p.1 ≤ 9 * p.2 ∧ 3 * p.2 ≤ p.1))) = true ∧
    ((List.zip ss aa).all (fun p =>
      ratios.any (fun r => decide (p.2 * r.2 = r.1 * p.1)))) = true ∧
    ((List.zip ratios.tail ratios).all (fun q =>
      decide (30 * (q.1.1 * q.2.2 - q.2.1 * q.1.2) ≤ q.2.2 * q.1.2))) = true ∧
    (1 : ℚ) / 3 - 3 / 10 = 1 / 30 := by
  refine ⟨by decide, by decide, by decide, by norm_num⟩

/-- Centred moments: `m2 = 3350081609/14440000`,
`m3 = -71619637971/3429500000 < 0 < sum c^3 = 27587327793/1000000`,
kurtosis `m4/m2^2 ∈ (7/4, 9/5)`, `m3^2/m2^3 < 1/10000`,
`R - max = 9/200`, `R + min = 363/200`, `sum (R - |c|) = 24739/50`. -/
theorem moments :
    (cs.map (fun x => x ^ 3)).sum = 27587327793 ∧
    (cs.map (fun x => x ^ 4)).sum = 373126362519475 ∧
    (cs.filter (fun x => 0 ≤ x)).sum = 27124 ∧
    (cs.filter (fun x => x < 0)).sum = -23053 := by decide

theorem moment_values :
    ((3543847 : ℚ) / 400) / 38 - (4071 / 3800) ^ 2 = 3350081609 / 14440000 ∧
    (27587327793 : ℚ) / 1000000 / 38
      - 3 * (4071 / 3800) * (((3543847 : ℚ) / 400) / 38)
      + 2 * (4071 / 3800) ^ 3 = -71619637971 / 3429500000 ∧
    (-71619637971 : ℚ) / 3429500000 < 0 ∧
    (0 : ℚ) < 27587327793 / 1000000 ∧
    (7 : ℚ) / 4 < (20159448926280342929 / 208513600000000)
      / (3350081609 / 14440000) ^ 2 ∧
    (20159448926280342929 : ℚ) / 208513600000000
      / (3350081609 / 14440000) ^ 2 < 9 / 5 ∧
    ((-71619637971 : ℚ) / 3429500000) ^ 2
      / (3350081609 / 14440000) ^ 3 < 1 / 10000 ∧
    (1049 : ℚ) / 40 - 2618 / 100 = 9 / 200 ∧
    (1049 : ℚ) / 40 + (-2441) / 100 = 363 / 200 ∧
    38 * (1049 : ℚ) / 40 - (27124 + 23053) / 100 = 24739 / 50 := by
  norm_num

end CollatzConjecture.BindingAnovaMoments
