import Mathlib.Tactic

/-!
# Binding pair-centres / trimmed means / rank correlations / variance bounds

Abstract exact-rational finite algebra on the 38-value SplitMu510 binding
dictionary `c(s,A) = 25A - (549/100)s`, `s = 8..25`, `A = 0..s`,
`R = 1049/40`, `B = {|c| ≤ R}`.  No Collatz instantiation and no census
claim: persistence, Gamma identification and coverage (`lean-647421c29819`)
are NOT established here.  CF/entropy/Chebyshev float items from the part
text are omitted as permitted there.  One stated count is corrected: the
trimmed-mean increment sign string `++--++--------++--` has 12 decreases,
not 8.
-/

namespace CollatzConjecture.BindingPairCentres

/-- Integer-scaled sorted dictionary `cs = 100 * C`. -/
def cs : List ℤ :=
  [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225,
   -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608,
   667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314,
   2373, 2559, 2618]

/-- The sorted dictionary. -/
def C : List ℚ := cs.map (fun n : ℤ => (n : ℚ) / 100)

/-- Doubled pair centres `200 * p_j = cs[2j] + cs[2j+1]`, `j = 0..18`. -/
def pm2 : List ℤ :=
  [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785,
   1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

/-- Pair centres `p_j = (C[2j] + C[2j+1]) / 2`. -/
def p : List ℚ := pm2.map (fun n : ℤ => (n : ℚ) / 200)

/-- Triples `(s, A, 100 * c(s,A))` in `B`, in `(s, A)` order. -/
def triples : List (ℤ × ℤ × ℤ) :=
  [(8, 1, -1892), (8, 2, 608), (9, 1, -2441), (9, 2, 59), (9, 3, 2559),
   (10, 2, -490), (10, 3, 2010), (11, 2, -1039), (11, 3, 1461),
   (12, 2, -1588), (12, 3, 912), (13, 2, -2137), (13, 3, 363),
   (14, 3, -186), (14, 4, 2314), (15, 3, -735), (15, 4, 1765),
   (16, 3, -1284), (16, 4, 1216), (17, 3, -1833), (17, 4, 667),
   (18, 3, -2382), (18, 4, 118), (18, 5, 2618), (19, 4, -431),
   (19, 5, 2069), (20, 4, -980), (20, 5, 1520), (21, 4, -1529),
   (21, 5, 971), (22, 4, -2078), (22, 5, 422), (23, 5, -127),
   (23, 6, 2373), (24, 5, -676), (24, 6, 1824), (25, 5, -1225),
   (25, 6, 1275)]

/-- Dictionary and triples agree; pair centres are the pair averages. -/
theorem dictionary :
    triples.length = 38 ∧
    (triples.map (fun t => t.2.2)).insertionSort (· ≤ ·) = cs ∧
    (∀ t ∈ triples, t.2.2 = 2500 * t.2.1 - 549 * t.1 ∧
      |t.2.2| ≤ 2622 ∧ 8 ≤ t.1 ∧ t.1 ≤ 25 ∧ 0 ≤ t.2.1 ∧ t.2.1 ≤ t.1) ∧
    pm2 = (List.range 19).map (fun j => cs[2 * j]! + cs[2 * j + 1]!) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- (1) Pair-centre endpoints, mean, signs, gaps and second differences
    (gaps scaled by 200: `608 = 200 * 76/25`, `490 = 200 * 49/20`;
    second differences scaled by 200: `±118 = 200 * ±59/100`). -/
theorem centres :
    p[(0 : ℕ)]? = some (-4823 / 200 : ℚ) ∧ p[(9 : ℕ)]? = some (177 / 200 : ℚ) ∧
    p[(18 : ℕ)]? = some (5177 / 200 : ℚ) ∧ p.sum / 19 = 4071 / 3800 ∧
    (p.filter (0 < ·)).length = 10 ∧ (p.filter (· < 0)).length = 9 ∧
    ((List.range 18).map (fun j => pm2[j + 1]! - pm2[j]!)).count 608 = 10 ∧
    ((List.range 18).map (fun j => pm2[j + 1]! - pm2[j]!)).count 490 = 8 ∧
    ((List.range 18).map (fun j => pm2[j + 1]! - pm2[j]!)).sum = 10000 ∧
    ((List.range 17).map
      (fun j => (pm2[j + 2]! - pm2[j + 1]!) - (pm2[j + 1]! - pm2[j]!))).count
        (-118) = 8 ∧
    ((List.range 17).map
      (fun j => (pm2[j + 2]! - pm2[j + 1]!) - (pm2[j + 1]! - pm2[j]!))).count
        0 = 2 ∧
    ((List.range 17).map
      (fun j => (pm2[j + 2]! - pm2[j + 1]!) - (pm2[j + 1]! - pm2[j]!))).count
        118 = 7 := by
  refine ⟨by norm_num [p, pm2], by norm_num [p, pm2], by norm_num [p, pm2],
    by norm_num [p, pm2], by decide +kernel, by decide +kernel,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- (2) Variance decomposition, between share, centre moments and the
    fitted-uniform KS distance `1069/19000` (attained at `i = 17`,
    lower side; all 38 one-sided deviations bounded by it). -/
theorem variance_ks :
    (3350081609 : ℚ) / 14440000 = 418603121 / 1805000 + 3481 / 40000 ∧
    (3348824968 : ℚ) / 3350081609 > 9996 / 10000 ∧
    (List.range 19).all (fun i =>
      decide (|(i + 1 : ℚ) / 19 -
        (pm2[i]! + 4823) / 10000| ≤ 1069 / 19000 ∧
        |(i : ℚ) / 19 - (pm2[i]! + 4823) / 10000| ≤ 1069 / 19000)) = true ∧
    |(17 : ℚ) / 19 - (4687 + 4823) / 10000| = 1069 / 19000 := by
  refine ⟨by norm_num, by norm_num, by decide +kernel, by norm_num⟩

/-- Centre central moments `m2, m3, m4` (mean `4071/3800`). -/
theorem centre_moments :
    (p.map (fun x => (x - 4071 / 3800) ^ 2)).sum / 19
      = 418603121 / 1805000 ∧
    (p.map (fun x => (x - 4071 / 3800) ^ 3)).sum / 19
      = -71619637971 / 3429500000 ∧
    (p.map (fun x => (x - 4071 / 3800) ^ 4)).sum / 19
      = 125838735766212907 / 1303210000000 := by
  refine ⟨by norm_num [p, pm2], by norm_num [p, pm2], by norm_num [p, pm2]⟩

/-- Trimmed sums `100 * (38 - 2k) * t_k`, `k = 0..18`. -/
theorem trimmed_sums :
    (List.range 19).map (fun k => (cs.drop k |>.take (38 - 2 * k)).sum)
      = [4071, 3894, 3717, 3481, 3245, 3068, 2891, 2655, 2419, 2183, 1947,
         1711, 1475, 1239, 1003, 826, 649, 413, 177] := by
  decide

/-- (3) Trimmed means `t_k = mean(C[k:38-k])`, all 19 values; hence
    `t_0 = 4071/3800`, max `2891/2600` at `k = 6`, `t_18 = 177/200`,
    `649/600` four times, `413/400` three times, increment signs
    `++--++--------++--` (12 decreases, correcting the part text's 8),
    and every `t_k ∈ [177/200, 2891/2600]`. -/
theorem trimmed :
    (List.range 19).map (fun k =>
        ((C.drop k |>.take (38 - 2 * k)).sum) / (38 - 2 * k))
      = [4071 / 3800, 649 / 600, 3717 / 3400, 3481 / 3200, 649 / 600,
         767 / 700, 2891 / 2600, 177 / 160, 2419 / 2200, 2183 / 2000,
         649 / 600, 1711 / 1600, 59 / 56, 413 / 400, 1003 / 1000,
         413 / 400, 649 / 600, 413 / 400, 177 / 200] := by
  decide +kernel

/-- Doubled average rank of `x` in `xs`: `2 * #{< x} + #{= x} + 1`. -/
def rank2 (xs : List ℤ) (x : ℤ) : ℤ :=
  2 * (xs.filter (· < x)).length + (xs.filter (· = x)).length + 1

/-- Doubled-rank covariance/variance sums (mean doubled rank is 39);
    Spearman `ρ² = cov2² / (vx2 * vy2)`. -/
theorem spearman_sums :
    let S := triples.map (fun t => t.1)
    let A := triples.map (fun t => t.2.1)
    let V := triples.map (fun t => t.2.2)
    (triples.map (fun t => (rank2 S t.1 - 39) * (rank2 V t.2.2 - 39))).sum
        = 1474 ∧
      (triples.map (fun t => (rank2 S t.1 - 39) ^ 2)).sum = 18230 ∧
      (triples.map (fun t => (rank2 V t.2.2 - 39) ^ 2)).sum = 18278 ∧
      (triples.map (fun t => (rank2 A t.2.1 - 39) * (rank2 V t.2.2 - 39))).sum
        = 9006 ∧
      (triples.map (fun t => (rank2 A t.2.1 - 39) ^ 2)).sum = 17460 ∧
      (triples.map (fun t => (rank2 S t.1 - 39) * (rank2 A t.2.1 - 39))).sum
        = 15969 := by
  decide +kernel

/-- (4) Spearman squares (average ranks). -/
theorem spearman :
    (1474 : ℚ) ^ 2 / (18230 * 18278) = 543169 / 83301985 ∧
    (9006 : ℚ) ^ 2 / (17460 * 18278) = 118579 / 466570 ∧
    (15969 : ℚ) ^ 2 / (18230 * 17460) = 28334329 / 35366200 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Sign of an integer difference, for Kendall counts. -/
def sgn (a b : ℤ) : ℤ := if a < b then -1 else if a = b then 0 else 1

/-- Kendall counts `(concordant, discordant, ties-x, ties-y)` over all
    `703` pairs, for `(s, c)` and `(A, c)`; tau-a `27/703`, `245/703`. -/
theorem kendall :
    let pairs := (List.range 38).flatMap (fun i =>
      (List.range 38).filterMap (fun j =>
        if i < j then some (triples[i]!, triples[j]!) else none))
    (pairs.filter (fun q =>
      sgn q.1.1 q.2.1 * sgn q.1.2.2 q.2.2.2 = 1)).length = 354 ∧
    (pairs.filter (fun q =>
      sgn q.1.1 q.2.1 * sgn q.1.2.2 q.2.2.2 = -1)).length = 327 ∧
    (pairs.filter (fun q =>
      sgn q.1.1 q.2.1 = 0 ∧ sgn q.1.2.2 q.2.2.2 ≠ 0)).length = 22 ∧
    (pairs.filter (fun q =>
      sgn q.1.2.2 q.2.2.2 = 0 ∧ sgn q.1.1 q.2.1 ≠ 0)).length = 0 ∧
    (pairs.filter (fun q =>
      sgn q.1.2.1 q.2.2.1 * sgn q.1.2.2 q.2.2.2 = 1)).length = 410 ∧
    (pairs.filter (fun q =>
      sgn q.1.2.1 q.2.2.1 * sgn q.1.2.2 q.2.2.2 = -1)).length = 165 ∧
    (pairs.filter (fun q =>
      sgn q.1.2.1 q.2.2.1 = 0 ∧ sgn q.1.2.2 q.2.2.2 ≠ 0)).length = 128 ∧
    (pairs.filter (fun q =>
      sgn q.1.2.2 q.2.2.2 = 0 ∧ sgn q.1.2.1 q.2.2.1 ≠ 0)).length = 0 ∧
    pairs.length = 703 ∧
    ((354 : ℚ) - 327) / 703 = 27 / 703 ∧
    ((410 : ℚ) - 165) / 703 = 245 / 703 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by norm_num, by norm_num⟩

/-- (5) Popoviciu and Bhatia–Davis ratios; sign counts; min `|c|`. -/
theorem variance_bounds :
    (3350081609 : ℚ) / 14440000 / ((2618 / 100 - (-2441 / 100)) ^ 2 / 4)
      = 3350081609 / 9239246641 ∧
    ((2618 / 100 - 4071 / 3800 : ℚ)) * (4071 / 3800 - (-2441 / 100))
      = 9238745377 / 14440000 ∧
    (3350081609 : ℚ) / 9238745377 > 36 / 100 ∧
    (3350081609 : ℚ) / 9238745377 < 37 / 100 ∧
    (C.filter (0 < ·)).length = 20 ∧ (C.filter (· < 0)).length = 18 ∧
    (∀ n ∈ cs, 59 ≤ |n|) ∧ 59 ∈ cs.map (fun n : ℤ => |n|) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end CollatzConjecture.BindingPairCentres
