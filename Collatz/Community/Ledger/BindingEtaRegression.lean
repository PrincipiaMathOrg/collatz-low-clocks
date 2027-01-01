import Mathlib.Tactic

namespace CollatzConjecture.BindingEtaRegression

/-- SplitMu510 binding dictionary, integer-scaled (`c100 = 100*c`,
`R = 1049/40`): eta-squared by modulus/parity/`d`/`s`/`s+A`/`A`
groupings, winsor/trim location, OLS and Spearman structure, pair-mean
variance ratio. Abstract finite algebra only; coverage, persistence
and consumer `lean-647421c29819` instantiation are caller hypotheses,
not established here. -/
def cs : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]
def pm2 : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921,
  -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]
def ss : List ℤ := [9, 18, 13, 22, 8, 17, 12, 21, 16, 25, 11, 20, 15, 24, 10, 19, 14, 23, 9, 18, 13, 22, 8, 17, 12, 21, 16, 25, 11, 20, 15, 24, 10, 19, 14, 23, 9, 18]
def aa : List ℤ := [1, 3, 2, 4, 1, 3, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 4, 6, 3, 5, 4, 6, 3, 5, 4, 6, 3, 5]

theorem pts_valid :
    cs.length = 38 ∧
    ((List.zip ss aa).map (fun p => 2500 * p.2 - 549 * p.1)) = cs ∧
    cs.sum = 4071 ∧ (cs.map (fun x => x ^ 2)).sum = 88596175 := by decide

/-- Group strata `(count, sum c100)`: `s mod 3`, `A mod 3`, `s mod 4`,
`A mod 4`, `s mod 9`. -/
theorem mod_strata :
    (List.range 3).map (fun r =>
      (((List.zip ss aa).filter (fun p => p.1 % 3 = (r : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.1 % 3 = (r : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
      [(14, 1475), (12, -290), (12, 2886)] ∧
    (List.range 3).map (fun r =>
      (((List.zip ss aa).filter (fun p => p.2 % 3 = (r : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.2 % 3 = (r : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
      [(13, 6357), (11, -3271), (14, 985)] ∧
    (List.range 4).map (fun r =>
      (((List.zip ss aa).filter (fun p => p.1 % 4 = (r : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.1 % 4 = (r : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
      [(10, -340), (11, -3271), (9, 2346), (8, 5336)] ∧
    (List.range 4).map (fun r =>
      (((List.zip ss aa).filter (fun p => p.2 % 4 = (r : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.2 % 4 = (r : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
      [(9, 1062), (10, 1239), (9, 885), (10, 885)] ∧
    (List.range 9).map (fun r =>
      (((List.zip ss aa).filter (fun p => p.1 % 9 = (r : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.1 % 9 = (r : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
      [(6, 531), (4, 3158), (4, 962), (4, -1234), (4, -3430), (4, 4374),
       (4, 2178), (4, -18), (4, -2450)] := by decide

/-- Eta-squared (`between SS / total SS`, total `3350081609/380000`):
modulus groupings and strict ordering
`A-mod4 < s-mod3 < A-mod3 < s-mod4 < s-mod9 < 3/20`. -/
theorem eta_mod :
    (1528159 : ℚ) / 1900000 / (3350081609 / 380000) = 1528159 / 16750408045 ∧
    (10482739 : ℚ) / 249375 / (3350081609 / 380000) = 335447648 / 70351713789 ∧
    (2717097193 : ℚ) / 7315000 / (3350081609 / 380000) = 10868388772 / 257956283893 ∧
    (394486647 : ℚ) / 836000 / (3350081609 / 380000) = 1972433235 / 36850897699 ∧
    (62353121 : ℚ) / 47500 / (3350081609 / 380000) = 498824968 / 3350081609 ∧
    (1528159 : ℚ) / 16750408045 < 335447648 / 70351713789 ∧
    (335447648 : ℚ) / 70351713789 < 10868388772 / 257956283893 ∧
    (10868388772 : ℚ) / 257956283893 < 1972433235 / 36850897699 ∧
    (1972433235 : ℚ) / 36850897699 < 498824968 / 3350081609 ∧
    (498824968 : ℚ) / 3350081609 < 3 / 20 := by norm_num

/-- Eta-squared: parity-joint `< 1/100000`, then `d`, `s`, `s+A`, `A`
with chain `parity < d < s < s+A < A`. -/
theorem eta_chain :
    (393353 : ℚ) / 17100000 / (3350081609 / 380000) = 393353 / 150753672405 ∧
    (393353 : ℚ) / 150753672405 < 1 / 100000 ∧
    (38489523 : ℚ) / 38000 / (3350081609 / 380000) = 384895230 / 3350081609 ∧
    (500081609 : ℚ) / 380000 / (3350081609 / 380000) = 500081609 / 3350081609 ∧
    (175151831 : ℚ) / 95000 / (3350081609 / 380000) = 700607324 / 3350081609 ∧
    (503947219 : ℚ) / 190000 / (3350081609 / 380000) = 1007894438 / 3350081609 ∧
    (393353 : ℚ) / 150753672405 < 384895230 / 3350081609 ∧
    (384895230 : ℚ) / 3350081609 < 500081609 / 3350081609 ∧
    (500081609 : ℚ) / 3350081609 < 700607324 / 3350081609 ∧
    (700607324 : ℚ) / 3350081609 < 1007894438 / 3350081609 := by norm_num

/-- Trimmed sums (drop `k` each tail) and winsorized sums/sumsq
(replace `k` each tail by the first retained value), `k = 1..5`. -/
theorem trim_winsor_sums :
    (cs.drop 1 |>.take 36).sum = 3894 ∧
    (cs.drop 2 |>.take 34).sum = 3717 ∧
    (cs.drop 3 |>.take 32).sum = 3481 ∧
    (cs.drop 4 |>.take 30).sum = 3245 ∧
    (cs.drop 5 |>.take 28).sum = 3068 ∧
    ((List.replicate 1 (-2382) ++ (cs.drop 1 |>.take 36) ++ [2559]).map
      (fun x => x ^ 2)).sum = 88006175 ∧
    ((List.replicate 2 (-2137) ++ (cs.drop 2 |>.take 34) ++
      List.replicate 2 2373).map (fun x => x ^ 2)).sum = 83957161 ∧
    ((List.replicate 3 (-2078) ++ (cs.drop 3 |>.take 32) ++
      List.replicate 3 2314).map (fun x => x ^ 2)).sum = 82381507 ∧
    ((List.replicate 4 (-1892) ++ (cs.drop 4 |>.take 30) ++
      List.replicate 4 2069).map (fun x => x ^ 2)).sum = 75132487 := by decide

/-- Trim means `649/600, 3717/3400, 3481/3200, 649/600, 767/700`
(all in `(1, 11/10)`); winsor means/vars `k = 1..4`:
means `4071/3800, 4189/3800, 4189/3800, 3953/3800`, population
variances `3327661609/14440000, 3172824397/14440000,
622589909/2888000, 2839408297/14440000`. -/
theorem trim_winsor_values :
    (3894 : ℚ) / 3600 = 649 / 600 ∧ (3717 : ℚ) / 3400 = 3717 / 3400 ∧
    (3481 : ℚ) / 3200 = 3481 / 3200 ∧ (3245 : ℚ) / 3000 = 649 / 600 ∧
    (3068 : ℚ) / 2800 = 767 / 700 ∧
    (1 : ℚ) < 649 / 600 ∧ (649 : ℚ) / 600 < 11 / 10 ∧
    (1 : ℚ) < 3717 / 3400 ∧ (3717 : ℚ) / 3400 < 11 / 10 ∧
    (1 : ℚ) < 3481 / 3200 ∧ (3481 : ℚ) / 3200 < 11 / 10 ∧
    (1 : ℚ) < 767 / 700 ∧ (767 : ℚ) / 700 < 11 / 10 ∧
    (88006175 : ℚ) / 10000 / 38 - (4071 / 3800) ^ 2 = 3327661609 / 14440000 ∧
    (83957161 : ℚ) / 10000 / 38 - (4189 / 3800) ^ 2 = 3172824397 / 14440000 ∧
    (82381507 : ℚ) / 10000 / 38 - (4189 / 3800) ^ 2 = 622589909 / 2888000 ∧
    (75132487 : ℚ) / 10000 / 38 - (3953 / 3800) ^ 2 = 2839408297 / 14440000 := by
  norm_num

/-- OLS sufficient sums and Spearman doubled-rank sums. -/
def rankS2 : List ℤ := [8, 46, 25, 63, 3, 41, 21, 59, 37, 75, 17, 55, 33, 71, 13, 51, 29, 67, 8, 46, 25, 63, 3, 41, 21, 59, 37, 75, 17, 55, 33, 71, 13, 51, 29, 67, 8, 46]
def rankA2 : List ℤ := [3, 27, 11, 46, 3, 27, 11, 46, 27, 63, 11, 46, 27, 63, 11, 46, 27, 63, 11, 46, 27, 63, 11, 46, 27, 63, 46, 74, 27, 63, 46, 74, 27, 63, 46, 74, 27, 63]

theorem regression_sums :
    ss.sum = 621 ∧ (ss.map (fun x => x ^ 2)).sum = 11175 ∧
    ((List.zip ss cs).map (fun p => p.1 * p.2)).sum = 84925 ∧
    aa.sum = 138 ∧ (aa.map (fun x => x ^ 2)).sum = 568 ∧
    ((List.zip aa cs).map (fun p => p.1 * p.2)).sum = 54088 ∧
    rankS2.sum = 1482 ∧ (rankS2.map (fun x => x ^ 2)).sum = 76028 ∧
    ((List.zip rankS2 (List.range' 1 38)).map
      (fun p => p.1 * (p.2 : ℤ))).sum = 29636 ∧
    rankA2.sum = 1482 ∧ (rankA2.map (fun x => x ^ 2)).sum = 75258 ∧
    ((List.zip rankA2 (List.range' 1 38)).map
      (fun p => p.1 * (p.2 : ℤ))).sum = 33402 := by decide

/-- OLS `c~s` slope `699059/3900900`, `R2 = 488683485481/130683333485481`;
`c~A` slope `746773/127000`, `R2 = 557669913529/2127301821715`;
Spearman `rho^2` for `s` is `543169/83301985`, for `A` is
`118579/466570` (from doubled-rank covariance/variance sums). -/
theorem regression_values :
    ((84925 : ℚ) / 100 - 621 * 4071 / 3800) / (11175 - 621 ^ 2 / 38)
      = 699059 / 3900900 ∧
    ((699059 : ℚ) / 3900900) ^ 2 * (11175 - 621 ^ 2 / 38)
      / (3350081609 / 380000) = 488683485481 / 130683333485481 ∧
    ((54088 : ℚ) / 100 - 138 * 4071 / 3800) / (568 - 138 ^ 2 / 38)
      = 746773 / 127000 ∧
    ((746773 : ℚ) / 127000) ^ 2 * (568 - 138 ^ 2 / 38)
      / (3350081609 / 380000) = 557669913529 / 2127301821715 ∧
    ((29636 : ℚ) / 2 - 38 * (1482 / 76) * (39 / 2)) ^ 2
      / (((76028 : ℚ) / 4 - 38 * (1482 / 76) ^ 2)
        * (38 * 37 * 39 / 12)) = 543169 / 83301985 ∧
    ((33402 : ℚ) / 2 - 38 * (1482 / 76) * (39 / 2)) ^ 2
      / (((75258 : ℚ) / 4 - 38 * (1482 / 76) ^ 2)
        * (38 * 37 * 39 / 12)) = 118579 / 466570 := by norm_num

/-- `Var(pm)/Var(C) = 3348824968/3350081609`, within-pair variance
`3481/40000`, top-10 sumsq share `43596113/88596175`, positive mean
`6781/500` (20 values), negative mean `-23053/1800` (18 values). -/
theorem pm_var :
    (pm2.map (fun x => x ^ 2)).sum = 177126211 ∧
    ((cs.drop 28).map (fun x => x ^ 2)).sum = 43596113 ∧
    (cs.filter (fun x => 0 < x)).length = 20 ∧
    (cs.filter (fun x => 0 < x)).sum = 27124 ∧
    (cs.filter (fun x => x < 0)).length = 18 ∧
    (cs.filter (fun x => x < 0)).sum = -23053 := by decide

theorem pm_var_values :
    ((177126211 : ℚ) / 40000 / 19 - (4071 / 3800) ^ 2)
      / ((3350081609 : ℚ) / 14440000) = 3348824968 / 3350081609 ∧
    ((59 : ℚ) / 200) ^ 2 = 3481 / 40000 ∧
    (43596113 : ℚ) / 88596175 = 43596113 / 88596175 ∧
    (27124 : ℚ) / 2000 = 6781 / 500 ∧
    (-23053 : ℚ) / 1800 = -23053 / 1800 := by norm_num

end CollatzConjecture.BindingEtaRegression
