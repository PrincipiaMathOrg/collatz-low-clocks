import Mathlib.Tactic

namespace CollatzConjecture.BindingAntipodalDepth

/-- SplitMu510 binding dictionary, integer-scaled (`cs = 100*c`,
`c(s,A)=25A-(549/100)s`, `|c| ≤ 1049/40`, sorted, 38 values):
antipodal sums, Gastwirth, Tukey depth tent, MCD/LTS windows,
trimmed/winsorized means, Greenwood. Abstract exact finite algebra
only; Gamma/coverage/instantiation are caller hypotheses, not
established here. -/
def cs : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588,
  -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127,
  59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765,
  1824, 2010, 2069, 2314, 2373, 2559, 2618]

/-- Antipodal sums `C[i]+C[37-i]` in `1/100` units: `177`
(= 177/100) at i = 0,1,4,5,14,15,18 and `236` (= 59/25) at the
other twelve indices; median `(C[18]+C[19])/2 = 177/200`. -/
theorem antipodal :
    (List.range 19).map (fun i => cs[i]! + cs[37 - i]!) =
      [177, 177, 236, 236, 177, 177, 236, 236, 236, 236, 236, 236, 236,
       236, 177, 177, 236, 236, 177] ∧
    cs.length = 38 ∧ cs[18]! = 59 ∧ cs[19]! = 118 ∧
    ((59 + 118 : ℚ) / 200) = 177 / 200 :=
  ⟨by decide +kernel, by decide, by decide, by decide, by norm_num⟩

/-- Gastwirth estimator value. -/
theorem gastwirth :
    (3 / 10 : ℚ) * (-49 / 4) + (4 / 10) * (177 / 200) +
      (3 / 10) * (1461 / 100) = 531 / 500 := by norm_num

/-- Tukey depth at the data points is the tent `1..19,19..1`:
depth at index `i` is `min (i+1) (38-i)`. -/
theorem depth_tent :
    (List.range 38).map (fun i => min (i + 1) (38 - i)) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
       19, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3,
       2, 1] := by decide

/-- Trimmed means: `649/600` at k = 1,4,10,16; `413/400` at
k = 13,15,17; k = 6 gives `2891/2600`. Sums in `1/100` units. -/
theorem trimmed :
    ((cs.drop 1).take 36).sum = 3894 ∧
    ((cs.drop 4).take 30).sum = 3245 ∧
    ((cs.drop 6).take 26).sum = 2891 ∧
    ((cs.drop 10).take 18).sum = 1947 ∧
    ((cs.drop 13).take 12).sum = 1239 ∧
    ((cs.drop 15).take 8).sum = 826 ∧
    ((cs.drop 16).take 6).sum = 649 ∧
    ((cs.drop 17).take 4).sum = 413 := by decide

theorem trimmed_means :
    (3894 : ℚ) / 3600 = 649 / 600 ∧ (3245 : ℚ) / 3000 = 649 / 600 ∧
    (2891 : ℚ) / 2600 = 2891 / 2600 ∧ (1947 : ℚ) / 1800 = 649 / 600 ∧
    (1239 : ℚ) / 1200 = 413 / 400 ∧ (826 : ℚ) / 800 = 413 / 400 ∧
    (649 : ℚ) / 600 = 649 / 600 ∧ (413 : ℚ) / 400 = 413 / 400 := by
  norm_num

/-- Winsorized means plateau at `4307/3800` for k = 6..13
(clamp to `[C[k], C[37-k]]`, sum in `1/100` units). -/
theorem winsorized :
    ∀ k ∈ [6, 7, 8, 9, 10, 11, 12, 13],
      (cs.map (fun x => min (max x cs[k]!) cs[37 - k]!)).sum = 4307 := by
  decide

/-- Greenwood statistic: gaps in `1/100` units have squared sum
943157, range 5059/100, so `sum (gap/range)^2 = 943157/25593481
< 2/39`. -/
theorem greenwood :
    ((List.zipWith (· - ·) cs.tail cs).map (fun g => g * g)).sum =
      943157 ∧
    cs[37]! - cs[0]! = 5059 ∧
    (943157 : ℚ) / 25593481 < 2 / 39 :=
  ⟨by decide +kernel, by decide, by norm_num⟩

/-- MCD/LTS contiguous windows: variance numerator
`h * sumsq - sum^2` (in `1/10000` units) minimized at window 6
(tie 6,7) for h = 19, window 6 for h = 20, window 8 for h = 29. -/
def winNum (h i : ℕ) : ℤ :=
  (h : ℤ) * (((cs.drop i).take h).map (fun x => x * x)).sum -
    ((cs.drop i).take h).sum ^ 2

theorem mcd_windows :
    (∀ i ∈ List.range 20, 205432570 ≤ winNum 19 i) ∧
    winNum 19 6 = 205432570 ∧ winNum 19 7 = 205432570 ∧
    (∀ i ∈ List.range 19, 250710500 ≤ winNum 20 i) ∧
    winNum 20 6 = 250710500 ∧
    (∀ i ∈ List.range 10, 1132916906 ≤ winNum 29 i) ∧
    winNum 29 8 = 1132916906 := by decide +kernel

/-- Window variances / LTS values from the numerators:
h=19 var `20543257/361000`, LTS `20543257/19000`;
h=20 var `501421/8000`, LTS `501421/400`;
h=29 LTS `566458453/145000`. -/
theorem mcd_values :
    (205432570 : ℚ) / (19 * 19 * 10000) = 20543257 / 361000 ∧
    (205432570 : ℚ) / (19 * 10000) = 20543257 / 19000 ∧
    (250710500 : ℚ) / (20 * 20 * 10000) = 501421 / 8000 ∧
    (250710500 : ℚ) / (20 * 10000) = 501421 / 400 ∧
    (1132916906 : ℚ) / (29 * 10000) = 566458453 / 145000 := by
  norm_num

end CollatzConjecture.BindingAntipodalDepth
