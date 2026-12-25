import Mathlib.Tactic

namespace CollatzConjecture.BindingEtaKendall

/-- SplitMu510 binding dictionary, integer-scaled (`c100 = 100*c`,
`R = 1049/40`): eta-squared for `s` moduli 8/10/11/12/13 and joint
`(A, s mod 3)`, Kendall concordance counts, `A`-strata, `c^4` top
shares and `|c|` Gini. Abstract finite algebra only; coverage,
persistence and consumer `lean-647421c29819` instantiation are caller
hypotheses, not established here. -/
def cs : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]
def ss : List ℤ := [9, 18, 13, 22, 8, 17, 12, 21, 16, 25, 11, 20, 15, 24, 10, 19, 14, 23, 9, 18, 13, 22, 8, 17, 12, 21, 16, 25, 11, 20, 15, 24, 10, 19, 14, 23, 9, 18]
def aa : List ℤ := [1, 3, 2, 4, 1, 3, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 2, 4, 3, 5, 4, 6, 3, 5, 4, 6, 3, 5, 4, 6, 3, 5]

theorem pts_valid :
    cs.length = 38 ∧
    ((List.zip ss aa).map (fun p => 2500 * p.2 - 549 * p.1)) = cs ∧
    cs.sum = 4071 := by decide

/-- `s`-modulus strata `(count, sum c100)` for moduli 8, 10, 11, 12, 13. -/
theorem mod_strata :
    (List.range 8).map (fun r =>
      (((List.zip ss aa).filter (fun p => p.1 % 8 = (r : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.1 % 8 = (r : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
      [(6, -204), (7, -939), (5, 1874), (4, 2060), (4, -136), (4, -2332),
       (4, 472), (4, 3276)] ∧
    (List.range 10).map (fun r =>
      (((List.zip ss aa).filter (fun p => p.1 % 10 = (r : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.1 % 10 = (r : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
      [(4, 2060), (4, -136), (4, -2332), (4, 472), (4, 3276), (4, 1080),
       (2, -68), (2, -1166), (5, -930), (5, 1815)] ∧
    (List.range 11).map (fun r =>
      (((List.zip ss aa).filter (fun p => p.1 % 11 = (r : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.1 % 11 = (r : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
      [(4, -1234), (4, 1570), (4, -626), (4, 2178), (2, 1030), (2, -68),
       (2, -1166), (3, 354), (4, 354), (5, 717), (4, 962)] ∧
    (List.range 12).map (fun r =>
      (((List.zip ss aa).filter (fun p => p.1 % 12 = (r : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.1 % 12 = (r : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
      [(4, 472), (4, -1724), (2, 2128), (2, 1030), (2, -68), (2, -1166),
       (3, 354), (2, 1638), (4, -744), (5, -381), (4, -136), (4, 2668)] ∧
    (List.range 13).map (fun r =>
      (((List.zip ss aa).filter (fun p => p.1 % 13 = (r : ℤ))).length,
       ((List.zip ss aa).filter (fun p => p.1 % 13 = (r : ℤ))).map
         (fun p => 2500 * p.2 - 549 * p.1) |>.sum)) =
      [(2, -1774), (2, 2128), (2, 1030), (2, -68), (2, -1166), (3, 354),
       (2, 1638), (2, 540), (4, -1842), (5, -1479), (4, 3766), (4, 1570),
       (4, -626)] := by decide

/-- Eta-squared values and ordering
`mod11 < mod8 < mod10 < mod12 < mod13`; joint `(A, s mod 3)` eta2
`169345661/478583087`, gain over `A` alone `177525189/3350081609`. -/
theorem eta_values :
    (7398735051 : ℚ) / 13300000 / (3350081609 / 380000)
      = 7398735051 / 117252856315 ∧
    (248261689 : ℚ) / 380000 / (3350081609 / 380000)
      = 248261689 / 3350081609 ∧
    (658253317 : ℚ) / 1900000 / (3350081609 / 380000)
      = 658253317 / 16750408045 ∧
    (1363103613 : ℚ) / 1900000 / (3350081609 / 380000)
      = 1363103613 / 16750408045 ∧
    (2220880273 : ℚ) / 1900000 / (3350081609 / 380000)
      = 2220880273 / 16750408045 ∧
    (658253317 : ℚ) / 16750408045 < 7398735051 / 117252856315 ∧
    (7398735051 : ℚ) / 117252856315 < 248261689 / 3350081609 ∧
    (248261689 : ℚ) / 3350081609 < 1363103613 / 16750408045 ∧
    (1363103613 : ℚ) / 16750408045 < 2220880273 / 16750408045 ∧
    (1185419627 : ℚ) / 380000 / (3350081609 / 380000)
      = 169345661 / 478583087 ∧
    (169345661 : ℚ) / 478583087 - 1007894438 / 3350081609
      = 177525189 / 3350081609 := by norm_num

/-- Kendall `(concordant, discordant, ties)` of sorted `C` against
`s`, `A`, `s-A`, `s+A`, `2A-s` (703 pairs each). -/
theorem kendall :
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => ss[i]! < ss[j]!)).length)).sum = 354 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => ss[j]! < ss[i]!)).length)).sum = 327 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => ss[i]! = ss[j]!)).length)).sum = 22 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => aa[i]! < aa[j]!)).length)).sum = 410 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => aa[j]! < aa[i]!)).length)).sum = 165 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => aa[i]! = aa[j]!)).length)).sum = 128 := by decide

theorem kendall2 :
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => ss[i]! - aa[i]! < ss[j]! - aa[j]!)).length)).sum = 316 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => ss[j]! - aa[j]! < ss[i]! - aa[i]!)).length)).sum = 355 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => ss[i]! - aa[i]! = ss[j]! - aa[j]!)).length)).sum = 32 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => ss[i]! + aa[i]! < ss[j]! + aa[j]!)).length)).sum = 376 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => ss[j]! + aa[j]! < ss[i]! + aa[i]!)).length)).sum = 312 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => ss[i]! + aa[i]! = ss[j]! + aa[j]!)).length)).sum = 15 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => 2 * aa[i]! - ss[i]! < 2 * aa[j]! - ss[j]!)).length)).sum = 402 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => 2 * aa[j]! - ss[j]! < 2 * aa[i]! - ss[i]!)).length)).sum = 256 ∧
    ((List.range 38).map (fun i =>
      ((List.range' (i + 1) (37 - i)).filter
        (fun j => 2 * aa[i]! - ss[i]! = 2 * aa[j]! - ss[j]!)).length)).sum = 45 := by
  decide

/-- `A`-strata `(count, sum c100, sumsq c100)` for `A = 1..6`. -/
theorem a_strata :
    (List.range' 1 6).map (fun a =>
      (((List.zip aa cs).filter (fun p => p.1 = (a : ℤ))).length,
       ((List.zip aa cs).filter (fun p => p.1 = (a : ℤ))).map
         (fun p => p.2) |>.sum,
       ((List.zip aa cs).filter (fun p => p.1 = (a : ℤ))).map
         (fun p => p.2 ^ 2) |>.sum)) =
      [(2, -4333, 9538145), (6, -4587, 8781279), (10, 885, 24943905),
       (9, 1062, 18209376), (8, 5572, 16539740), (3, 5472, 10583730)] := by
  decide

/-- `A`-strata means and sumsq shares. -/
theorem a_strata_values :
    (-4333 : ℚ) / 200 = -4333 / 200 ∧ (-4587 : ℚ) / 600 = -1529 / 200 ∧
    (885 : ℚ) / 1000 = 177 / 200 ∧ (1062 : ℚ) / 900 = 59 / 50 ∧
    (5572 : ℚ) / 800 = 1393 / 200 ∧ (5472 : ℚ) / 300 = 456 / 25 ∧
    (9538145 : ℚ) / 88596175 = 1907629 / 17719235 ∧
    (8781279 : ℚ) / 88596175 = 8781279 / 88596175 ∧
    (24943905 : ℚ) / 88596175 = 4988781 / 17719235 ∧
    (18209376 : ℚ) / 88596175 = 18209376 / 88596175 ∧
    (16539740 : ℚ) / 88596175 = 3307948 / 17719235 ∧
    (10583730 : ℚ) / 88596175 = 2116746 / 17719235 := by norm_num

/-- `c^4` top-3/5/10 shares (by `|c|`) and `|c|` Gini
`638173/1906726` (sorted `|c100|` weighted sum 1297538, sum 50177). -/
theorem c4_gini :
    (cs.map (fun x => x ^ 4)).sum = 373126362519475 ∧
    (2618 ^ 4 + 2559 ^ 4 + 2441 ^ 4 : ℤ) = 125362373432498 ∧
    (2618 ^ 4 + 2559 ^ 4 + 2441 ^ 4 + 2382 ^ 4 + 2373 ^ 4 : ℤ)
      = 189265400804915 ∧
    (2618 ^ 4 + 2559 ^ 4 + 2441 ^ 4 + 2382 ^ 4 + 2373 ^ 4 + 2314 ^ 4
      + 2137 ^ 4 + 2078 ^ 4 + 2069 ^ 4 + 2010 ^ 4 : ℤ)
      = 292085650407669 ∧
    (cs.map (fun x => |x|)).sum = 50177 := by decide

theorem c4_gini_values :
    (125362373432498 : ℚ) / 373126362519475
      = 125362373432498 / 373126362519475 ∧
    (189265400804915 : ℚ) / 373126362519475
      = 37853080160983 / 74625272503895 ∧
    (292085650407669 : ℚ) / 373126362519475
      = 292085650407669 / 373126362519475 ∧
    2 * (1297538 : ℚ) / (38 * 50177) - 39 / 38 = 638173 / 1906726 := by
  norm_num

end CollatzConjecture.BindingEtaKendall
