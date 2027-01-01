import Mathlib.Tactic

set_option maxRecDepth 10000

/-!
# Binding depth-mids / variance decrease / pairdiff / uniform-fit / Dixon / sign-bins

Abstract exact-rational finite algebra for `c(s,A) = 25*A - 549*s/100`,
`s ∈ [8,25]`, `A ∈ [0,s]`, `R = 1049/40`, binding `|c| ≤ R` (38 values),
`C` the sorted binding values, halves `g1` (`s ≤ 16`) and `g2` (`s ≥ 17`).
No Collatz instantiation, no census claim; persistence/Gamma/coverage are
NOT established. All statistics are exact finite computations (`decide`),
scaled by 100 to integers where possible.
-/

namespace BindingSplitMu510

/-- Scaled value `100 * c(s,A) = 2500*A - 549*s`. -/
@[reducible] def c100 (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

@[reducible] def allPairs : List (ℕ × ℕ) :=
  (List.range 18).flatMap fun i =>
    let s := i + 8
    (List.range (s + 1)).map fun A => (s, A)

/-- Binding pairs: `|c100| ≤ 2622` iff `|c| ≤ 1049/40` since `100*R = 2622.5`. -/
@[reducible] def bindingPairs : List (ℕ × ℕ) :=
  allPairs.filter fun p => |c100 p| ≤ 2622

/-- Sorted scaled binding values `100 * C`. -/
@[reducible] def C100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

/-- Sorted binding values. -/
@[reducible] def C : List ℚ := C100.map fun x => (x : ℚ) / 100

@[reducible] def g1_100 : List ℤ := [-2441, -2137, -1892, -1588, -1284, -1039, -735, -490, -186, 59, 363, 608, 912, 1216, 1461, 1765, 2010, 2314, 2559]

@[reducible] def g2_100 : List ℤ := [-2382, -2078, -1833, -1529, -1225, -980, -676, -431, -127, 118, 422, 667, 971, 1275, 1520, 1824, 2069, 2373, 2618]

theorem binding_length : bindingPairs.length = 38 := by decide +kernel

theorem C100_sorted_eq :
    (bindingPairs.map c100).insertionSort (· ≤ ·) = C100 := by decide +kernel

theorem g1_sorted_eq :
    ((bindingPairs.filter fun p => p.1 ≤ 16).map c100).insertionSort (· ≤ ·)
      = g1_100 := by decide +kernel

theorem g2_sorted_eq :
    ((bindingPairs.filter fun p => 17 ≤ p.1).map c100).insertionSort (· ≤ ·)
      = g2_100 := by decide +kernel

theorem halves_lengths : g1_100.length = 19 ∧ g2_100.length = 19 := by decide +kernel

/-- `g2 = g1 + 59/100` elementwise (scaled: `+59`). -/
theorem g2_eq_g1_add : g2_100 = g1_100.map (· + 59) := by decide +kernel

theorem C_length : C.length = 38 := by decide +kernel

theorem C_sorted : C.Pairwise (· ≤ ·) := by decide +kernel

theorem median_mean :
    (C.getD 18 0 + C.getD 19 0) / 2 = 177 / 200
      ∧ C.sum / 38 = 4071 / 3800 := by decide +kernel

/-- Depth-region midpoints `(C[h-1] + C[38-h]) / 2`, `h = 1..19`. -/
@[reducible] def mids : List ℚ :=
  (List.range 19).map fun i => (C.getD i 0 + C.getD (37 - i) 0) / 2

theorem mids_counts :
    (mids.filter fun x => x = 59 / 50).length = 12
      ∧ (mids.filter fun x => x = 177 / 200).length = 7
      ∧ mids.getD 0 0 = 177 / 200
      ∧ mids.getD 18 0 = 177 / 200 := by decide +kernel

/-- Population variance (own mean). -/
@[reducible] def varOf (xs : List ℚ) : ℚ :=
  let m := xs.sum / xs.length
  (xs.map fun x => (x - m) ^ 2).sum / xs.length

/-- Winsorized variances, `k = 0..18` (clamp to `[C[k], C[37-k]]`, `/38`). -/
@[reducible] def winsVars : List ℚ :=
  (List.range 19).map fun k =>
    varOf (C.map fun x => min (max x (C.getD k 0)) (C.getD (37 - k) 0))

/-- Trimmed variances of `C[k..37-k]`, own mean, `k = 0..18`. -/
@[reducible] def trimVars : List ℚ :=
  (List.range 19).map fun k => varOf ((C.drop k).take (38 - 2 * k))

theorem wins_strictly_decreasing : winsVars.Pairwise (· > ·) := by decide +kernel

theorem trim_strictly_decreasing : trimVars.Pairwise (· > ·) := by decide +kernel

theorem var_endpoints :
    winsVars.getD 0 0 = 3350081609 / 14440000
      ∧ winsVars.getD 18 0 = 3481 / 40000
      ∧ trimVars.getD 0 0 = 3350081609 / 14440000
      ∧ trimVars.getD 18 0 = 3481 / 40000 := by decide +kernel

/-- Scaled pairwise absolute differences `100 * |C[i] - C[j]|`, `i < j`. -/
@[reducible] def diffs100 : List ℤ :=
  (List.range 38).flatMap fun i =>
    (List.range 38).filterMap fun j =>
      if i < j then some |C100.getD i 0 - C100.getD j 0| else none

theorem diffs_stats :
    diffs100.length = 703
      ∧ (diffs100.insertionSort (· ≤ ·)).getD 0 0 = 59
      ∧ (diffs100.insertionSort (· ≤ ·)).getD 702 0 = 5059
      ∧ (diffs100.insertionSort (· ≤ ·)).getD 351 0 = 1647
      ∧ (diffs100.filter fun d => d = 549).length = 32
      ∧ (diffs100.filter fun d => d = 304).length = 28
      ∧ (diffs100.filter fun d => d = 853).length = 27 := by decide +kernel

/-- Median pairwise difference `1647/100 = (C[30] - C[7]) / 2`. -/
theorem diff_median_formula :
    (C.getD 30 0 - C.getD 7 0) / 2 = 1647 / 100 := by decide +kernel

@[reducible] def abs100 : List ℤ := C100.map fun x => |x|

theorem abs_stats :
    (abs100.insertionSort (· ≤ ·)).getD 0 0 = 59
      ∧ ((abs100.insertionSort (· ≤ ·)).getD 18 0
          + (abs100.insertionSort (· ≤ ·)).getD 19 0 : ℚ) / 200 = 2559 / 200
      ∧ (abs100.sum : ℚ) / 3800 = 50177 / 3800
      ∧ (abs100.insertionSort (· ≤ ·)).getD 37 0 = 2618
      ∧ (abs100.filter fun d => d ≤ 500).length = 8
      ∧ (abs100.filter fun d => d ≤ 1000).length = 15
      ∧ (abs100.filter fun d => d ≤ 1500).length = 21
      ∧ (abs100.filter fun d => d ≤ 2000).length = 28 := by decide +kernel

/-- Fitted-uniform values `u_i = (C[i] - C[0]) / (5059/100)`. -/
@[reducible] def u : List ℚ :=
  (List.range 38).map fun i => (C.getD i 0 - C.getD 0 0) / (5059 / 100)

@[reducible] def dPlus : ℚ :=
  ((List.range 38).map fun (i : ℕ) => ((i : ℚ) + 1) / 38 - u.getD i 0).foldr max 0

@[reducible] def dMinus : ℚ :=
  ((List.range 38).map fun i => u.getD i 0 - (i : ℚ) / 38).foldr max 0

theorem uniform_fit :
    dPlus = 3938 / 96121
      ∧ dMinus = 4342 / 96121
      ∧ ((List.range 38).filter fun i => u.getD i 0 - (i : ℚ) / 38 = 4342 / 96121)
          = [34]
      ∧ dPlus + dMinus = 8280 / 96121
      ∧ u.sum / 38 = 96829 / 192242 := by decide +kernel

/-- Cramér-von Mises `W2` (descriptive, endpoints fitted, no p-value). -/
@[reducible] def cvmW2 : ℚ :=
  ((List.range 38).map fun i =>
    (u.getD i 0 - (2 * (i : ℚ) + 1) / 76) ^ 2).sum + 1 / (12 * 38)

theorem cvm_watson :
    cvmW2 = 33066907 / 2917656834
      ∧ cvmW2 - 38 * (u.sum / 38 - 1 / 2) ^ 2 = 31563115 / 2917656834 := by
  decide +kernel

theorem dixon :
    C.getD 1 0 - C.getD 0 0 = 59 / 100
      ∧ C.getD 37 0 - C.getD 36 0 = 59 / 100
      ∧ (C.getD 1 0 - C.getD 0 0) / (C.getD 37 0 - C.getD 0 0) = 59 / 5059
      ∧ (C.getD 37 0 - C.getD 36 0) / (C.getD 37 0 - C.getD 0 0) = 59 / 5059
      ∧ (C.getD 1 0 - C.getD 0 0) / (C.getD 36 0 - C.getD 0 0) = 59 / 5000
      ∧ (C.getD 37 0 - C.getD 36 0) / (C.getD 37 0 - C.getD 1 0) = 59 / 5000 := by
  decide +kernel

theorem centre_gap :
    C.getD 17 0 = -127 / 100 ∧ C.getD 18 0 = 59 / 100
      ∧ ∀ x ∈ C, x ≤ -127 / 100 ∨ 59 / 100 ≤ x := by decide +kernel

theorem exceedance :
    (C.filter fun x => x ≤ -20).length = 4
      ∧ (C.filter fun x => x ≤ -10).length = 11
      ∧ (C.filter fun x => x ≤ 0).length = 18
      ∧ (C.filter fun x => x ≤ 177 / 200).length = 19
      ∧ (C.filter fun x => x ≤ 4071 / 3800).length = 19
      ∧ (C.filter fun x => x ≤ 59 / 50).length = 20
      ∧ (C.filter fun x => x ≤ 10).length = 26
      ∧ (C.filter fun x => x ≤ 20).length = 32 := by decide +kernel

/-- Sign balance in each half: 10 positive, 9 negative; sums `59/4`, `649/25`. -/
theorem sign_balance :
    (g1_100.filter fun x => 0 < x).length = 10
      ∧ (g1_100.filter fun x => x < 0).length = 9
      ∧ (g1_100.sum : ℚ) / 100 = 59 / 4
      ∧ (g2_100.filter fun x => 0 < x).length = 10
      ∧ (g2_100.filter fun x => x < 0).length = 9
      ∧ (g2_100.sum : ℚ) / 100 = 649 / 25 := by decide +kernel

/-- `A`-strata `(pos, neg)` for `A = 1..6`. -/
theorem a_strata :
    (List.range 6).map (fun i =>
      let A := i + 1
      ((bindingPairs.filter fun p => p.2 = A ∧ 0 < c100 p).length,
       (bindingPairs.filter fun p => p.2 = A ∧ c100 p < 0).length))
      = [(0, 2), (2, 4), (5, 5), (5, 4), (5, 3), (3, 0)] := by decide +kernel

theorem bins :
    (List.range 11).map (fun i =>
      (C.filter fun x => -25 + 5 * (i : ℚ) ≤ x ∧ x < -20 + 5 * (i : ℚ)).length)
      = [4, 4, 3, 3, 4, 4, 4, 3, 3, 4, 2]
      ∧ (List.range 6).map (fun i =>
        (C.filter fun x => -25 + 10 * (i : ℚ) ≤ x ∧ x < -15 + 10 * (i : ℚ)).length)
        = [8, 6, 8, 7, 7, 2] := by decide +kernel

end BindingSplitMu510
