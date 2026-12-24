import Mathlib

/-!
# Binding SplitMu510: pm lags 8-18, antipodal, adjacency, abs/sign, diagonal

Abstract exact-rational finite algebra for `c(s,A) = 25A - (549/100)s`,
`s = 8..25`, `A = 0..s`, `R = 1049/40`, binding set `B = {|c| <= R}`
(38 values), `C` the sorted values, `pm[k] = (C[2k] + C[2k+1])/2`,
mean `m = 4071/3800`.  Everything is integer-scaled: `c100 = 100c`,
`C100 = 100C`, `pm200 = 200pm`, deviations `dev = 19*pm200 - 4071`
(so `pm - m = dev/3800`).  No Collatz instantiation, no census claim;
persistence/Gamma/coverage are NOT established (coverage consumer
`lean-647421c29819`).
-/

namespace CollatzConjecture.BindingPmLag818

/-- `100 * c(s,A)` where `c(s,A) = 25A - (549/100)s`. -/
def c100 (s A : ℕ) : ℤ := 2500 * A - 549 * s

/-- The 38 binding pairs `(s, A)`, `8 <= s <= 25`, `A <= s`, `|c| <= 1049/40`. -/
def pts : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]

/-- Sorted binding values times 100. -/
def C100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

/-- Pair means times 200: `pm200[k] = C100[2k] + C100[2k+1]`. -/
def pm200 : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

/-- Scaled deviations: `pm[k] - 4071/3800 = dev[k] / 3800`. -/
def dev : List ℤ := [-95708, -84156, -74846, -63294, -51742, -42432, -30880, -21570, -10018, -708, 10844, 20154, 31706, 43258, 52568, 64120, 73430, 84982, 94292]

/-- Autocovariance/variance ratio at a lag, from scaled deviations. -/
def lagNum (lag : ℕ) : ℤ :=
  ((List.range (19 - lag)).map (fun i => dev[i]! * dev[i + lag]!)).sum

def lagRatio (lag : ℕ) : ℚ :=
  lagNum lag / (19 - lag) * 19 / (dev.map (fun d => d * d)).sum

theorem dev_sq_sum : (dev.map (fun d => d * d)).sum = 63627674392 := by decide

theorem lagNum_values :
    lagNum 8 = -7324582204 ∧ lagNum 9 = -13310912172 ∧
    lagNum 10 = -18330887396 ∧ lagNum 11 = -22253677828 ∧
    lagNum 12 = -24984962148 ∧ lagNum 13 = -26408990000 ∧
    lagNum 14 = -26180910016 ∧ lagNum 15 = -24645052660 ∧
    lagNum 16 = -21236962664 ∧ lagNum 17 = -16068694808 ∧
    lagNum 18 = -9024498736 := by decide

/-- Completeness: the binding pairs are exactly `pts`. -/
theorem pts_complete :
    ((List.range 18).flatMap (fun i =>
      (List.range (i + 9)).map (fun A => (i + 8, A)))).filter
        (fun p => |c100 p.1 p.2| <= 2622) = pts := by decide

theorem pts_length : pts.length = 38 := by decide

/-- `C100` is sorted and is the multiset of binding values. -/
theorem C100_sorted : C100.Pairwise (· <= ·) := by decide

theorem C100_values :
    (pts.map (fun p => c100 p.1 p.2)).countP (fun x => x ∈ C100) = 38 ∧
    C100.length = 38 ∧ (∀ x ∈ C100, ∃ p ∈ pts, c100 p.1 p.2 = x) := by decide

theorem pm200_eq :
    pm200 = (List.range 19).map (fun k => C100[2 * k]! + C100[2 * k + 1]!) := by
  decide

theorem dev_eq : dev = pm200.map (fun x => 19 * x - 4071) := by decide

/-- Mean of pair means: `sum pm200 = 19 * 4071 / 19` scaled, i.e. mean
`4071/3800`; equivalently deviations sum to zero. -/
theorem dev_sum_zero : dev.sum = 0 := by decide

/-- (1) Lag ratios 8..18: exact values at lags 8, 12, 18, the
`-1` crossing between lags 11 and 12, and strict decrease. -/
theorem lag8 : lagRatio 8 = -1831145551 / 9209268662 := by
  norm_num [lagRatio, dev_sq_sum, lagNum_values]

theorem lag12 : lagRatio 12 = -6246240537 / 5860443694 := by
  norm_num [lagRatio, dev_sq_sum, lagNum_values]

theorem lag18 : lagRatio 18 = -1128062342 / 418603121 := by
  norm_num [lagRatio, dev_sq_sum, lagNum_values]

theorem lag11_gt_neg_one : -1 < lagRatio 11 := by norm_num [lagRatio, dev_sq_sum, lagNum_values]

theorem lag12_lt_neg_one : lagRatio 12 < -1 := by norm_num [lagRatio, dev_sq_sum, lagNum_values]

theorem lags_strictly_decreasing :
    lagRatio 8 > lagRatio 9 ∧ lagRatio 9 > lagRatio 10 ∧
    lagRatio 10 > lagRatio 11 ∧ lagRatio 11 > lagRatio 12 ∧
    lagRatio 12 > lagRatio 13 ∧ lagRatio 13 > lagRatio 14 ∧
    lagRatio 14 > lagRatio 15 ∧ lagRatio 15 > lagRatio 16 ∧
    lagRatio 16 > lagRatio 17 ∧ lagRatio 17 > lagRatio 18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [lagRatio, dev_sq_sum, lagNum_values]

/-- (2) Antipodal sums of `C` (scaled by 100): only `177` (7 times)
and `59/25 * 100 = 236` (12 times), for `k = 0..18`. -/
theorem antipodal_C :
    (List.range 19).map (fun k => C100[k]! + C100[37 - k]!) =
      [177, 177, 236, 236, 177, 177, 236, 236, 236, 236,
       236, 236, 236, 236, 177, 177, 236, 236, 177] := by decide

/-- Antipodal pair-mean sums (scaled by 200): `177/100` and `59/25`. -/
theorem antipodal_pm :
    (List.range 19).map (fun k => pm200[k]! + pm200[18 - k]!) =
      [354, 472, 354, 472, 472, 472, 472, 354, 472, 354,
       472, 354, 472, 472, 472, 472, 354, 472, 354] := by decide

/-- (3) Lattice adjacency.  Offset `(2,-1)`: 10 pairs, all
positive-to-negative, `c`-step `-1799/50` (scaled `-3598`). -/
theorem adjacency_2_neg1 :
    (pts.filter (fun p => (p.1 + 2, p.2 - 1) ∈ pts)).length = 10 ∧
    ∀ p ∈ pts, (p.1 + 2, p.2 - 1) ∈ pts →
      c100 (p.1 + 2) (p.2 - 1) - c100 p.1 p.2 = -3598 ∧
      0 < c100 p.1 p.2 ∧ c100 (p.1 + 2) (p.2 - 1) < 0 := by decide

/-- Offset `(0,2)`: 2 pairs, all negative-to-positive, step `50`. -/
theorem adjacency_0_2 :
    (pts.filter (fun p => (p.1, p.2 + 2) ∈ pts)).length = 2 ∧
    ∀ p ∈ pts, (p.1, p.2 + 2) ∈ pts →
      c100 p.1 (p.2 + 2) - c100 p.1 p.2 = 5000 ∧
      c100 p.1 p.2 < 0 ∧ 0 < c100 p.1 (p.2 + 2) := by decide

/-- Offset `(2,0)`: 26 pairs, 18 same-sign, step `-549/50`. -/
theorem adjacency_2_0 :
    (pts.filter (fun p => (p.1 + 2, p.2) ∈ pts)).length = 26 ∧
    (pts.filter (fun p => (p.1 + 2, p.2) ∈ pts ∧
      (0 < c100 p.1 p.2) = (0 < c100 (p.1 + 2) p.2))).length = 18 ∧
    ∀ p ∈ pts, (p.1 + 2, p.2) ∈ pts →
      c100 (p.1 + 2) p.2 - c100 p.1 p.2 = -1098 := by decide

/-- (4) Absolute/sign sums (scaled): `sum |C| = 50177/100`,
positive sum `6781/25`, negative sum `-23053/100`. -/
theorem abs_sign_sums :
    (C100.map (fun x => |x|)).sum = 50177 ∧
    (C100.filter (0 < ·)).sum = 27124 ∧
    (C100.filter (· < 0)).sum = -23053 := by decide

/-- Consecutive pairs are sign-homogeneous; `sum |pm| = 50177/200`
(scaled by 200) and 10 pair means are positive. -/
theorem pair_signs :
    (∀ k ∈ List.range 19, (0 < C100[2 * k]!) = (0 < C100[2 * k + 1]!)) ∧
    (pm200.map (fun x => |x|)).sum = 50177 ∧
    (pm200.filter (0 < ·)).length = 10 := by decide

/-- (5) Diagonal strata `d = s - A`, `d = 6..20`: counts. -/
theorem strata_counts :
    (List.range 15).map (fun i =>
      (pts.filter (fun p => p.1 - p.2 = i + 6)).length) =
      [2, 3, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3, 3, 2, 1] := by decide

/-- Every stratum `d = 7..19` is mixed-sign. -/
theorem strata_mixed :
    ∀ d ∈ List.range 13,
      (∃ p ∈ pts, p.1 - p.2 = d + 7 ∧ 0 < c100 p.1 p.2) ∧
      (∃ p ∈ pts, p.1 - p.2 = d + 7 ∧ c100 p.1 p.2 < 0) := by decide

/-- `d = 6`: both positive, sum `3167/100`; `d = 20`: only `-49/4`. -/
theorem strata_ends :
    (pts.filter (fun p => p.1 - p.2 = 6)).map (fun p => c100 p.1 p.2) =
      [608, 2559] ∧
    (pts.filter (fun p => p.1 - p.2 = 20)).map (fun p => c100 p.1 p.2) =
      [-1225] := by decide

/-- `A/s ∈ [1/9, 1/3]` on binding pairs, both bounds attained at `s = 9`. -/
theorem ratio_bounds :
    (∀ p ∈ pts, p.1 <= 9 * p.2 ∧ 3 * p.2 <= p.1) ∧
    (9, 1) ∈ pts ∧ (9, 3) ∈ pts := by decide

#print axioms lag8
#print axioms lags_strictly_decreasing
#print axioms antipodal_C
#print axioms adjacency_2_0
#print axioms strata_counts

end CollatzConjecture.BindingPmLag818
