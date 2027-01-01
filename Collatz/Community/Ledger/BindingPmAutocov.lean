import Mathlib

namespace CollatzConjecture.BindingPmAutocov

/-!
Abstract finite algebra for the SplitMu510 binding dictionary
`c(s,A) = 25A - 549s/100`, `R = 1049/40`, 38 binding entries,
sorted values `C`, pair means `pm[k] = (C[2k] + C[2k+1]) / 2`.
Consumer `lean-647421c29819`; persistence/coverage NOT established.
-/

def R : ℚ := 1049 / 40

def cval (p : ℕ × ℕ) : ℚ := 25 * p.2 - 549 * p.1 / 100

def Cval (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

def binding : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]

/-- Sorted `c` values. -/
def sortedC : List ℚ :=
  [-2441/100, -2382/100, -2137/100, -2078/100, -1892/100, -1833/100,
   -1588/100, -1529/100, -1284/100, -1225/100, -1039/100, -980/100,
   -735/100, -676/100, -490/100, -431/100, -186/100, -127/100, 59/100,
   118/100, 363/100, 422/100, 608/100, 667/100, 912/100, 971/100,
   1216/100, 1275/100, 1461/100, 1520/100, 1765/100, 1824/100,
   2010/100, 2069/100, 2314/100, 2373/100, 2559/100, 2618/100]

/-- Pair means `pm[k]`, scaled by 200 as integers. -/
def pm200 : List ℤ :=
  [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177,
   785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

def pm : List ℚ := pm200.map (fun x => x / 200)

theorem binding_count : binding.length = 38 ∧ pm.length = 19 := by decide

set_option maxRecDepth 8192 in
theorem sortedC_perm : (binding.map Cval).Perm
    [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225,
     -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422,
     608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069,
     2314, 2373, 2559, 2618] := by
  decide

theorem pm_mean : pm.sum / 19 = 4071 / 3800 := by
  norm_num [pm, pm200]

-- Lag-1 autocovariance (divided by 18) over variance (divided by 19).
theorem pm_lag1 :
    (((pm.zip pm.tail).map
        (fun q => (q.1 - 4071 / 3800) * (q.2 - 4071 / 3800))).sum / 18) /
      ((pm.map (fun x => (x - 4071 / 3800) ^ 2)).sum / 19)
      = 2232842717 / 2511618726 ∧
    (8 / 9 : ℚ) < 2232842717 / 2511618726 ∧
    (2232842717 : ℚ) / 2511618726 < 9 / 10 := by
  norm_num [pm, pm200]

theorem c_thirds :
    (sortedC.take 13).sum = -21143 / 100 ∧
    (sortedC.take 13).sum / 13 = -21143 / 1300 ∧
    ((sortedC.drop 13).take 13).sum = 221 / 10 ∧
    ((sortedC.drop 13).take 13).sum / 13 = 17 / 10 ∧
    (sortedC.drop 26).sum = 5751 / 25 ∧
    (sortedC.drop 26).sum / 12 = 1917 / 100 := by
  norm_num [sortedC]

theorem pm_quartiles :
    pm[4]? = some (-2509 / 200 : ℚ) ∧ pm[9]? = some (177 / 200 : ℚ) ∧
    pm[14]? = some (2981 / 200 : ℚ) ∧
    (2981 / 200 : ℚ) - (-2509 / 200) = 549 / 20 := by
  norm_num [pm, pm200]

theorem pm_boundary :
    (∀ x ∈ pm, 17 / 50 ≤ R - x) ∧ (∃ x ∈ pm, R - x = 17 / 50) ∧
    (∀ x ∈ pm, 211 / 100 ≤ x + R) ∧ (∃ x ∈ pm, x + R = 211 / 100) ∧
    (pm.filter (fun x => 4071 / 3800 < x)).length = 9 ∧
    (pm.filter (fun x => x < 4071 / 3800)).length = 10 := by
  norm_num [pm, pm200, R]

theorem a_sign :
    ((binding.filter (fun p => p.2 = 1)).filter (fun p => 0 < Cval p)).length = 0 ∧
    ((binding.filter (fun p => p.2 = 1)).filter (fun p => Cval p < 0)).length = 2 ∧
    ((binding.filter (fun p => p.2 = 2)).filter (fun p => 0 < Cval p)).length = 2 ∧
    ((binding.filter (fun p => p.2 = 2)).filter (fun p => Cval p < 0)).length = 4 ∧
    ((binding.filter (fun p => p.2 = 3)).filter (fun p => 0 < Cval p)).length = 5 ∧
    ((binding.filter (fun p => p.2 = 3)).filter (fun p => Cval p < 0)).length = 5 ∧
    ((binding.filter (fun p => p.2 = 4)).filter (fun p => 0 < Cval p)).length = 5 ∧
    ((binding.filter (fun p => p.2 = 4)).filter (fun p => Cval p < 0)).length = 4 ∧
    ((binding.filter (fun p => p.2 = 5)).filter (fun p => 0 < Cval p)).length = 5 ∧
    ((binding.filter (fun p => p.2 = 5)).filter (fun p => Cval p < 0)).length = 3 ∧
    ((binding.filter (fun p => p.2 = 6)).filter (fun p => 0 < Cval p)).length = 3 ∧
    ((binding.filter (fun p => p.2 = 6)).filter (fun p => Cval p < 0)).length = 0 := by
  decide

theorem widths :
    (binding.filter (fun p => min R (R - cval p) = R)).length = 18 ∧
    (binding.map (fun p => min R (R - cval p))).sum = 72531 / 100 ∧
    (∀ p ∈ binding, 9 / 200 ≤ min R (R - cval p)) ∧
    (∃ p ∈ binding, min R (R - cval p) = 9 / 200) ∧
    (binding.filter (fun p => min R (R - cval p) = 127 / 200)).length = 1 ∧
    (binding.filter (fun p => min R (R - cval p) = 499 / 200)).length = 1 ∧
    (binding.filter (fun p => min R (R - cval p) = 617 / 200)).length = 1 ∧
    (binding.filter (fun p => min R (R - cval p) < 617 / 200)).length = 3 := by
  norm_num [binding, cval, R]

/-- Positive pair differences of `pm`, scaled by 200. -/
def pmDiffs200 : List ℤ :=
  ((pm200.product pm200).filter (fun q => q.1 < q.2)).map
    (fun q => q.2 - q.1)

set_option maxRecDepth 65536 in
theorem pm_pairdiffs :
    pmDiffs200.length = 171 ∧ pmDiffs200.dedup.length = 33 ∧
    (pmDiffs200.filter (fun d => d = 490)).length = 8 ∧
    (pmDiffs200.filter (fun d => d = 608)).length = 10 ∧
    (pmDiffs200.filter (fun d => d = 1098)).length = 15 ∧
    (pmDiffs200.filter (fun d => d < 3294)).length = 80 ∧
    (pmDiffs200.filter (fun d => d = 3294)).length = 8 ∧
    (∀ d ∈ pmDiffs200, 490 ≤ d ∧ d ≤ 10000) ∧
    (10000 : ℚ) / 200 = 50 ∧ (3294 : ℚ) / 200 = 1647 / 100 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by norm_num, by norm_num⟩

end CollatzConjecture.BindingPmAutocov
