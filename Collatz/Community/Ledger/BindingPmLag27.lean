import Mathlib

set_option maxRecDepth 10000

/-!
# Binding SplitMu510: pm lags 2-7, width reciprocals, sign runs,
weighted means, lattice adjacency

Abstract exact-rational finite algebra for `c(s,A) = 25A - (549/100)s`,
`s = 8..25`, `A = 0..s`, `R = 1049/40`, binding set `B = {|c| <= R}`
(38 values), `C` sorted values, `pm[k] = (C[2k] + C[2k+1])/2`, mean
`m = 4071/3800`, widths `w = min(R, R - c)`.  Integer-scaled:
`c100 = 100c`, `pm200 = 200pm`, `dev = 19*pm200 - 4071`,
`w200 = 200w = min(5245, 5245 - 2*C100)`.  No Collatz instantiation,
no census claim; persistence/Gamma/coverage NOT established
(coverage consumer `lean-647421c29819`).
-/

namespace CollatzConjecture.BindingPmLag27

def c100 (s A : ℕ) : ℤ := 2500 * A - 549 * s

def pts : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]

def C100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

def pm200 : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

def dev : List ℤ := [-95708, -84156, -74846, -63294, -51742, -42432, -30880, -21570, -10018, -708, 10844, 20154, 31706, 43258, 52568, 64120, 73430, 84982, 94292]

/-- Widths times 200, in sorted-`C` order. -/
def w200 : List ℤ := [5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5127, 5009, 4519, 4401, 4029, 3911, 3421, 3303, 2813, 2695, 2323, 2205, 1715, 1597, 1225, 1107, 617, 499, 127, 9]

def lagNum (lag : ℕ) : ℤ :=
  ((List.range (19 - lag)).map (fun i => dev[i]! * dev[i + lag]!)).sum

def lagRatio (lag : ℕ) : ℚ :=
  lagNum lag / (19 - lag) * 19 / (dev.map (fun d => d * d)).sum

theorem pts_complete :
    ((List.range 18).flatMap (fun i =>
      (List.range (i + 9)).map (fun A => (i + 8, A)))).filter
        (fun p => |c100 p.1 p.2| <= 2622) = pts := by decide

theorem C100_sorted : C100.Pairwise (· <= ·) := by decide

theorem pm200_eq :
    pm200 = (List.range 19).map (fun k => C100[2 * k]! + C100[2 * k + 1]!) := by
  decide

theorem dev_eq : dev = pm200.map (fun x => 19 * x - 4071) := by decide

theorem w200_eq :
    w200 = C100.map (fun x => min 5245 (5245 - 2 * x)) := by decide

theorem dev_sq_sum : (dev.map (fun d => d * d)).sum = 63627674392 := by decide

theorem lagNum_values :
    lagNum 1 = 53588225208 ∧ lagNum 2 = 43652119152 ∧
    lagNum 3 = 33898597852 ∧ lagNum 4 = 24453464792 ∧
    lagNum 5 = 15656544776 ∧ lagNum 6 = 7163507340 ∧
    lagNum 7 = -456165684 := by decide

/-- (1) Exact lag ratios 2..7. -/
theorem lag2 : lagRatio 2 = 5456514894 / 7116253057 := by
  norm_num [lagRatio, dev_sq_sum, lagNum_values]

theorem lag3 : lagRatio 3 = 8474649463 / 13395299872 := by
  norm_num [lagRatio, dev_sq_sum, lagNum_values]

theorem lag4 : lagRatio 4 = 3056683099 / 6279046815 := by
  norm_num [lagRatio, dev_sq_sum, lagNum_values]

theorem lag5 : lagRatio 5 = 1957068097 / 5860443694 := by
  norm_num [lagRatio, dev_sq_sum, lagNum_values]

theorem lag6 : lagRatio 6 = 1790876835 / 10883681146 := by
  norm_num [lagRatio, dev_sq_sum, lagNum_values]

theorem lag7 : lagRatio 7 = -38013807 / 3348824968 := by
  norm_num [lagRatio, dev_sq_sum, lagNum_values]

/-- Strict decrease `lag1 > ... > lag6 > 0 > lag7`. -/
theorem lags_decreasing :
    lagRatio 1 > lagRatio 2 ∧ lagRatio 2 > lagRatio 3 ∧
    lagRatio 3 > lagRatio 4 ∧ lagRatio 4 > lagRatio 5 ∧
    lagRatio 5 > lagRatio 6 ∧ lagRatio 6 > 0 ∧ 0 > lagRatio 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [lagRatio, dev_sq_sum, lagNum_values]

/-- Sum of reciprocal widths `sum 1/w = sum 200/w200`. -/
def recipSum : ℚ := (w200.map (fun x => (200 : ℚ) / x)).sum

/-- (2) `sum 1/w ∈ (53/2, 133/5)`. -/
theorem recipSum_bounds : 53 / 2 < recipSum ∧ recipSum < 2651 / 100 := by
  norm_num [recipSum, w200]

/-- Stated form: `sum 1/w ∈ (53/2, 133/5)`. -/
theorem recipSum_bounds_stated : 53 / 2 < recipSum ∧ recipSum < 133 / 5 :=
  ⟨recipSum_bounds.1, by linarith [recipSum_bounds.2]⟩

/-- Smallest width is `9/200`; its reciprocal share `(200/9)/sum`
lies in `(5/6, 17/20)`. -/
theorem smallest_width_share :
    w200.min? = some 9 ∧ 5 / 6 < (200 / 9) / recipSum ∧
    (200 / 9) / recipSum < 17 / 20 := by
  have hS := recipSum_bounds
  have hpos : (0 : ℚ) < recipSum := by linarith [hS.1]
  refine ⟨by decide, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]; linarith [hS.2]
  · rw [div_lt_iff₀ hpos]; linarith [hS.1]

/-- Reciprocal sum excluding the smallest width, in `(17/4, 43/10)`. -/
theorem recipSum_excl_bounds :
    17 / 4 < recipSum - 200 / 9 ∧ recipSum - 200 / 9 < 43 / 10 :=
  ⟨by linarith [recipSum_bounds.1], by linarith [recipSum_bounds.2]⟩

/-- 18 full widths `w = R` contribute `18/R = 720/1049`. -/
theorem full_widths :
    (w200.filter (· = 5245)).length = 18 ∧
    (18 : ℚ) / (1049 / 40) = 720 / 1049 :=
  ⟨by decide, by norm_num⟩

/-- Sign sequence of binding values in `(s,A)` lex order. -/
def signs : List Bool := [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true]

theorem signs_eq :
    signs = pts.map (fun p => decide (0 < c100 p.1 p.2)) := by decide

/-- (3) 20 positive, 18 negative; 35 sign transitions (36 runs);
equal adjacent pairs exactly at indices 3 and 22, both positive
(34 singleton runs + 2 positive doubletons, run indices 3 and 21). -/
theorem sign_runs :
    (signs.filter id).length = 20 ∧ (signs.filter (fun b => !b)).length = 18 ∧
    (signs.zip signs.tail).countP (fun p => p.1 != p.2) = 35 ∧
    (List.range 37).filter (fun i : ℕ => signs[i]! == signs[i + 1]!) = ([3, 22] : List ℕ) ∧
    signs.getD 3 false = true ∧ signs.getD 22 false = true := by decide

/-- (4) Weighted pair means: forward (weights `k+1`) `89413/9500`,
reverse `-34529/4750`, symmetric about `m = 4071/3800`. -/
theorem weighted_fwd :
    ((List.range 19).map (fun k : ℕ => ((k : ℤ) + 1) * pm200.getD k 0)).sum = 357652 := by
  norm_num [pm200, List.range_succ]

theorem weighted_rev :
    ((List.range 19).map (fun k : ℕ => (19 - (k : ℤ)) * pm200.getD k 0)).sum = -276232 := by
  norm_num [pm200, List.range_succ]

theorem weighted_means :
    ((List.range 19).map (fun k : ℕ => ((k : ℤ) + 1) * pm200.getD k 0)).sum = 357652 ∧
    ((List.range 19).map (fun k : ℕ => (19 - (k : ℤ)) * pm200.getD k 0)).sum = -276232 ∧
    (357652 : ℚ) / (200 * 190) = 89413 / 9500 ∧
    (-276232 : ℚ) / (200 * 190) = -34529 / 4750 ∧
    (89413 : ℚ) / 9500 - 4071 / 3800 = 158471 / 19000 ∧
    (4071 : ℚ) / 3800 - (-34529 / 4750) = 158471 / 19000 :=
  ⟨weighted_fwd, weighted_rev, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- (5) Lattice adjacency same-sign counts and `c`-steps (scaled):
`(1,-1)` 0/15 step `-3049/100`; `(0,1)` 2/20 step `25`;
`(1,0)` 28/32 step `-549/100`; `(1,1)` 10/23 step `1951/100`. -/
theorem adjacency_1_neg1 :
    (pts.filter (fun p => (p.1 + 1, p.2 - 1) ∈ pts)).length = 15 ∧
    (pts.filter (fun p => (p.1 + 1, p.2 - 1) ∈ pts ∧
      (0 < c100 p.1 p.2) = (0 < c100 (p.1 + 1) (p.2 - 1)))).length = 0 ∧
    ∀ p ∈ pts, (p.1 + 1, p.2 - 1) ∈ pts →
      c100 (p.1 + 1) (p.2 - 1) - c100 p.1 p.2 = -3049 := by decide

theorem adjacency_0_1 :
    (pts.filter (fun p => (p.1, p.2 + 1) ∈ pts)).length = 20 ∧
    (pts.filter (fun p => (p.1, p.2 + 1) ∈ pts ∧
      (0 < c100 p.1 p.2) = (0 < c100 p.1 (p.2 + 1)))).length = 2 ∧
    ∀ p ∈ pts, (p.1, p.2 + 1) ∈ pts →
      c100 p.1 (p.2 + 1) - c100 p.1 p.2 = 2500 := by decide

theorem adjacency_1_0 :
    (pts.filter (fun p => (p.1 + 1, p.2) ∈ pts)).length = 32 ∧
    (pts.filter (fun p => (p.1 + 1, p.2) ∈ pts ∧
      (0 < c100 p.1 p.2) = (0 < c100 (p.1 + 1) p.2))).length = 28 ∧
    ∀ p ∈ pts, (p.1 + 1, p.2) ∈ pts →
      c100 (p.1 + 1) p.2 - c100 p.1 p.2 = -549 := by decide

theorem adjacency_1_1 :
    (pts.filter (fun p => (p.1 + 1, p.2 + 1) ∈ pts)).length = 23 ∧
    (pts.filter (fun p => (p.1 + 1, p.2 + 1) ∈ pts ∧
      (0 < c100 p.1 p.2) = (0 < c100 (p.1 + 1) (p.2 + 1)))).length = 10 ∧
    ∀ p ∈ pts, (p.1 + 1, p.2 + 1) ∈ pts →
      c100 (p.1 + 1) (p.2 + 1) - c100 p.1 p.2 = 1951 := by decide

#print axioms lag2
#print axioms recipSum_bounds
#print axioms sign_runs
#print axioms weighted_means

end CollatzConjecture.BindingPmLag27
