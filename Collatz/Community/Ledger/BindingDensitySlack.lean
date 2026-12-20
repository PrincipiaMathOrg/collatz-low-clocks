import Mathlib.Tactic

set_option maxRecDepth 10000

/-!
# Binding density / slack / universal window / shape pairs / residues

Abstract finite algebra for `c(s,A) = 25*A - 549*s/100`, `s ∈ [8,25]`,
`A ∈ [0,s]`, `R = 1049/40`, `phimin = -3373/200`, `phimax = 234/25`
(note `phimax - phimin = R`). Binding means `|c| ≤ R`.
All counts/statistics are exact finite computations (`decide` on the
explicit pair list, scaled by 100 to integers where possible).
Coverage and persistence are NOT established.
-/

namespace BindingDensitySlack

/-- Scaled value `100 * c(s,A) = 2500*A - 549*s`. -/
@[reducible] def c100 (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

/-- The value `c(s,A) = 25*A - 549*s/100` as a rational. -/
@[reducible] def cval (p : ℕ × ℕ) : ℚ := c100 p / 100

/-- `R = 1049/40`. -/
@[reducible] def R : ℚ := 1049 / 40

@[reducible] def phimin : ℚ := -3373 / 200

@[reducible] def phimax : ℚ := 234 / 25

/-- All `(s,A)` with `s ∈ [8,25]`, `A ∈ [0,s]`: 315 pairs. -/
@[reducible] def allPairs : List (ℕ × ℕ) :=
  (List.range 18).flatMap fun i =>
    let s := i + 8
    (List.range (s + 1)).map fun A => (s, A)

/-- Binding pairs: `|c| ≤ R`. -/
@[reducible] def bindingPairs : List (ℕ × ℕ) :=
  allPairs.filter fun p => |c100 p| ≤ 2622

theorem allPairs_length : allPairs.length = 315 := by decide

/-- (1) 38 of 315 pairs are binding. -/
theorem binding_length : bindingPairs.length = 38 := by decide

/-- Explicit binding list (kernel computation on the integer filter). -/
theorem bindingPairs_eq : bindingPairs = [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] := by decide

/-- Integer filter is exactly binding: `|c100| ≤ 2622 ↔ |c| ≤ 1049/40`
since `100 * R = 2622.5`. Soundness and completeness over all pairs. -/
theorem binding_spec :
    (∀ p ∈ bindingPairs, |cval p| ≤ R)
      ∧ (∀ p ∈ allPairs, |cval p| ≤ R → p ∈ bindingPairs) := by
  constructor
  · intro p hp
    have h : |c100 p| ≤ 2622 := by
      have := hp
      simp only [bindingPairs, List.mem_filter] at this
      simpa using this.2
    have h2 : |(c100 p : ℚ)| ≤ 2622 := by exact_mod_cast h
    have hc : |cval p| = |(c100 p : ℚ)| / 100 := by
      unfold cval; rw [abs_div]; norm_num
    unfold R
    rw [hc]
    linarith [h2]
  · intro p hp hle
    have h2 : |(c100 p : ℚ)| ≤ 5245 / 2 := by
      have hc : |cval p| = |(c100 p : ℚ)| / 100 := by
        unfold cval; rw [abs_div]; norm_num
      have := hle
      unfold R at this
      rw [hc] at this
      linarith [this]
    have h : |c100 p| ≤ 2622 := by
      by_contra hc
      push_neg at hc
      have h3 : (2623 : ℚ) ≤ |(c100 p : ℚ)| := by
        have : (2623 : ℤ) ≤ |c100 p| := hc
        exact_mod_cast this
      linarith [h2, h3]
    simp only [bindingPairs, List.mem_filter]
    exact ⟨hp, by simpa using h⟩

/-- Per-`s` binding counts for `s = 8..25`: 2 each except `s=9,18` give 3. -/
theorem per_s_counts :
    (List.range 18).map
        (fun i => (bindingPairs.filter fun p => p.1 = i + 8).length)
      = [2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2] := by
  decide

/-- Sorted scaled binding values. -/
@[reducible] def sortedC100 : List ℤ :=
  [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

theorem sortedC100_perm : sortedC100.Perm (bindingPairs.map c100) := by
  rw [bindingPairs_eq]; decide

theorem sortedC100_sorted : sortedC100.Pairwise (· ≤ ·) := by decide

/-- Median pair of binding values: `59/100` and `59/50`
(scaled: 59 and 118 at positions 18, 19 of 38). -/
theorem median_pair :
    sortedC100[18]? = some 59 ∧ sortedC100[19]? = some 118 := by decide

theorem sum_map_cval (l : List (ℕ × ℕ)) :
    (l.map cval).sum = ((l.map c100).sum : ℚ) / 100 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; unfold cval; push_cast; ring

theorem sum_map_cval_sq (l : List (ℕ × ℕ)) :
    (l.map fun p => cval p ^ 2).sum
      = ((l.map fun p => c100 p ^ 2).sum : ℚ) / 10000 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]; unfold cval; push_cast; ring

theorem sum_map_abs_cval (l : List (ℕ × ℕ)) :
    (l.map fun p => |cval p|).sum
      = ((l.map fun p => |c100 p|).sum : ℚ) / 100 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hc : |cval a| = |(c100 a : ℚ)| / 100 := by
        unfold cval; rw [abs_div]; norm_num
      rw [hc]
      push_cast
      ring

theorem sum_c100 : (bindingPairs.map c100).sum = 4071 := by decide

theorem sum_c : (bindingPairs.map cval).sum = 4071 / 100 := by
  rw [sum_map_cval, sum_c100]; norm_num

theorem sum_c_sq :
    (bindingPairs.map fun p => cval p ^ 2).sum = 3543847 / 400 := by
  have h : (bindingPairs.map fun p => c100 p ^ 2).sum = 88596175 := by decide
  rw [sum_map_cval_sq, h]; norm_num

/-- Population variance of binding values. -/
theorem variance :
    (bindingPairs.map fun p => cval p ^ 2).sum / 38
        - ((bindingPairs.map cval).sum / 38) ^ 2
      = 3350081609 / 14440000 := by
  rw [sum_c_sq, sum_c]; norm_num

theorem mean_abs :
    (bindingPairs.map fun p => |cval p|).sum / 38 = 50177 / 3800 := by
  have h : (bindingPairs.map fun p => |c100 p|).sum = 50177 := by decide
  rw [sum_map_abs_cval, h]; norm_num

/-- Slack `R - |c|`, scaled by 200: `5245 - 2*|c100|`. -/
@[reducible] def slack200 (p : ℕ × ℕ) : ℤ := 5245 - 2 * |c100 p|

@[reducible] def sortedSlack200 : List ℤ :=
  [9, 127, 363, 481, 499, 617, 971, 1089, 1107, 1225, 1461, 1579, 1597, 1715, 2069, 2187, 2205, 2323, 2677, 2695, 2795, 2813, 3167, 3285, 3303, 3421, 3775, 3893, 3911, 4029, 4265, 4383, 4401, 4519, 4873, 4991, 5009, 5127]

theorem sortedSlack200_perm :
    sortedSlack200.Perm (bindingPairs.map slack200) := by
  rw [bindingPairs_eq]; decide

theorem sortedSlack200_sorted : sortedSlack200.Pairwise (· ≤ ·) := by decide

/-- (2) Three smallest slacks: `9/200`, `127/200`, `363/200`. -/
theorem smallest_slacks :
    sortedSlack200[0]? = some 9 ∧ sortedSlack200[1]? = some 127
      ∧ sortedSlack200[2]? = some 363 := by decide

/-- Minimum slack `9/200` is attained at `(s,A) = (18,5)`. -/
theorem min_slack_attained :
    (18, 5) ∈ bindingPairs ∧ R - |cval (18, 5)| = 9 / 200 := by
  constructor
  · decide
  · norm_num [R, cval, c100]

/-- Slack threshold counts for `1/10, 1/2, 1, 2, 5`: `1,1,2,3,7`. -/
theorem slack_counts :
    (bindingPairs.filter fun p => slack200 p ≤ 20).length = 1
      ∧ (bindingPairs.filter fun p => slack200 p ≤ 100).length = 1
      ∧ (bindingPairs.filter fun p => slack200 p ≤ 200).length = 2
      ∧ (bindingPairs.filter fun p => slack200 p ≤ 400).length = 3
      ∧ (bindingPairs.filter fun p => slack200 p ≤ 1000).length = 7 := by
  decide

/-- Keeping counts for `R' = 26,25,20,15,10,5`: `37,36,28,21,15,8`. -/
theorem keep_counts :
    (bindingPairs.filter fun p => |c100 p| ≤ 2600).length = 37
      ∧ (bindingPairs.filter fun p => |c100 p| ≤ 2500).length = 36
      ∧ (bindingPairs.filter fun p => |c100 p| ≤ 2000).length = 28
      ∧ (bindingPairs.filter fun p => |c100 p| ≤ 1500).length = 21
      ∧ (bindingPairs.filter fun p => |c100 p| ≤ 1000).length = 15
      ∧ (bindingPairs.filter fun p => |c100 p| ≤ 500).length = 8 := by
  decide

/-- Maximum binding value `1309/50`, attained at `(18,5)`. -/
theorem max_c :
    (∀ p ∈ bindingPairs, cval p ≤ 1309 / 50)
      ∧ cval (18, 5) = 1309 / 50 := by
  constructor
  · intro p hp
    have h : c100 p ≤ 2618 := by
      have h' : ∀ q ∈ bindingPairs, c100 q ≤ 2618 := by decide
      exact h' p hp
    have h2 : (c100 p : ℚ) ≤ 2618 := by exact_mod_cast h
    unfold cval
    linarith [h2]
  · norm_num [cval, c100]

/-- (3) Common feasible start window: every binding `c` admits starts
`Phi0 ≥ phimin + c`, and `phimin + c ≤ 1863/200` for all binding `c`,
so `[1863/200, phimax] = [1863/200, 234/25]` (width `9/200`) works
for all binding pairs simultaneously. -/
theorem common_start :
    (∀ p ∈ bindingPairs, phimin + cval p ≤ 1863 / 200)
      ∧ phimax - 1863 / 200 = 9 / 200
      ∧ phimax = 234 / 25 := by
  refine ⟨?_, by norm_num [phimax], rfl⟩
  intro p hp
  have h : c100 p ≤ 2618 := by
    have h' : ∀ q ∈ bindingPairs, c100 q ≤ 2618 := by decide
    exact h' p hp
  have h2 : (c100 p : ℚ) ≤ 2618 := by exact_mod_cast h
  unfold phimin cval
  linarith [h2]

/-- Common landing window `[-3373/200, -841/50]`, width `9/200`:
`phimax - c ≥ -841/50` for every binding `c`. -/
theorem common_landing :
    (∀ p ∈ bindingPairs, -841 / 50 ≤ phimax - cval p)
      ∧ -841 / 50 - phimin = 9 / 200
      ∧ phimin = -3373 / 200 := by
  refine ⟨?_, by norm_num [phimin], rfl⟩
  intro p hp
  have h : c100 p ≤ 2618 := by
    have h' : ∀ q ∈ bindingPairs, c100 q ≤ 2618 := by decide
    exact h' p hp
  have h2 : (c100 p : ℚ) ≤ 2618 := by exact_mod_cast h
  unfold phimax cval
  linarith [h2]

/-- Feasible-window width for a binding value: `min R (R - c)`
(the start interval `[max phimin (phimin+c), phimax]`, using
`phimax - phimin = R`). -/
@[reducible] def width (p : ℕ × ℕ) : ℚ := min R (R - cval p)

theorem range_width : phimax - phimin = R := by norm_num [phimin, phimax, R]

@[reducible] def width200 (p : ℕ × ℕ) : ℤ := min 5245 (5245 - 2 * c100 p)

theorem width_eq (p : ℕ × ℕ) : width p = (width200 p : ℚ) / 200 := by
  have hc : cval p = (c100 p : ℚ) / 100 := by
    unfold cval c100; push_cast; ring
  unfold width width200 R
  by_cases h : c100 p ≤ 0
  · have hq : (c100 p : ℚ) ≤ 0 := by exact_mod_cast h
    rw [min_eq_left (by rw [hc]; linarith),
      min_eq_left (by omega : (5245 : ℤ) ≤ 5245 - 2 * c100 p)]
    norm_num
  · push_neg at h
    have hq : (0 : ℚ) ≤ c100 p := by exact_mod_cast h.le
    rw [min_eq_right (by rw [hc]; linarith),
      min_eq_right (by omega : 5245 - 2 * c100 p ≤ (5245 : ℤ)), hc]
    push_cast
    ring

theorem width_sum : (bindingPairs.map width).sum = 72531 / 100 := by
  have h : (bindingPairs.map width200).sum = 145062 := by decide
  have h2 : (bindingPairs.map width).sum
      = ((bindingPairs.map width200).sum : ℚ) / 200 := by
    induction bindingPairs with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, width_eq]; push_cast; ring
  rw [h2, h]; norm_num

@[reducible] def sortedWidth200 : List ℤ :=
  [9, 127, 499, 617, 1107, 1225, 1597, 1715, 2205, 2323, 2695, 2813, 3303, 3421, 3911, 4029, 4401, 4519, 5009, 5127, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245]

theorem sortedWidth200_perm :
    sortedWidth200.Perm (bindingPairs.map width200) := by
  rw [bindingPairs_eq]; decide

theorem sortedWidth200_sorted : sortedWidth200.Pairwise (· ≤ ·) := by decide

/-- Median width pair, scaled by 200: `5009/200`, `5127/200`
(via `width_eq`). -/
theorem width_median :
    sortedWidth200[18]? = some 5009
      ∧ sortedWidth200[19]? = some 5127 := by decide

/-- Ordered binding pairs. -/
@[reducible] def bindingOrderedPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  bindingPairs.flatMap fun p => bindingPairs.map fun q => (p, q)

/-- (4) Consecutive-`s` ordered pairs: 76 total, 12 with sum `> R`,
35 with sum `≤ 0`. -/
theorem consecutive_s_pairs :
    (bindingOrderedPairs.filter fun pq => pq.2.1 = pq.1.1 + 1).length = 76
      ∧ (bindingOrderedPairs.filter fun pq =>
          pq.2.1 = pq.1.1 + 1 ∧ 2622 < c100 pq.1 + c100 pq.2).length = 12
      ∧ (bindingOrderedPairs.filter fun pq =>
          pq.2.1 = pq.1.1 + 1 ∧ c100 pq.1 + c100 pq.2 ≤ 0).length = 35 := by
  decide

/-- Same-`A` distinct ordered pairs: 256 total, 38 with sum `> R`,
112 with sum `≤ 0`. -/
theorem same_A_pairs :
    (bindingOrderedPairs.filter fun pq =>
        pq.1.2 = pq.2.2 ∧ pq.1 ≠ pq.2).length = 256
      ∧ (bindingOrderedPairs.filter fun pq =>
          pq.1.2 = pq.2.2 ∧ pq.1 ≠ pq.2
            ∧ 2622 < c100 pq.1 + c100 pq.2).length = 38
      ∧ (bindingOrderedPairs.filter fun pq =>
          pq.1.2 = pq.2.2 ∧ pq.1 ≠ pq.2
            ∧ c100 pq.1 + c100 pq.2 ≤ 0).length = 112 := by
  decide

/-- (5) Residue of `100*c` mod 100 depends only on `s`:
`c100 (s,A) % 100 = (-49*s) % 100`. -/
theorem residue_only_s (s A : ℕ) :
    c100 (s, A) % 100 = (-49 * s : ℤ) % 100 := by
  unfold c100
  omega

/-- 18 distinct residues among binding pairs, with multiplicities
sixteen 2's and two 3's (explicit residue list, both inclusions). -/
theorem residue_counts :
    (∀ r ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 59, 61, 63, 65, 67, 69, 71, 73, 75],
        (bindingPairs.filter fun p => c100 p % 100 = r).length = 2
          ∨ (bindingPairs.filter fun p => c100 p % 100 = r).length = 3)
      ∧ (∀ p ∈ bindingPairs,
          c100 p % 100 ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 59, 61, 63, 65, 67, 69, 71, 73, 75])
      ∧ ([8, 10, 12, 14, 16, 18, 20, 22, 24, 59, 61, 63, 65, 67, 69, 71, 73, 75] : List ℤ).length = 18
      ∧ (([8, 10, 12, 14, 16, 18, 20, 22, 24, 59, 61, 63, 65, 67, 69, 71, 73, 75] : List ℤ).map
          fun r => (bindingPairs.filter fun p => c100 p % 100 = r).length
        )
        = [2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2] := by
  decide

end BindingDensitySlack
