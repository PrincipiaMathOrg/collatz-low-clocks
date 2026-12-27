import Mathlib.Tactic

namespace CollatzConjecture.BindingGapsNN

/-- SplitMu510 binding dictionary, integer-scaled: `c100 s A = 100 * c(s,A)`
with `c(s,A) = 25A - 549s/100`, `R = 1049/40`, so `|c| ≤ R` iff
`|c100| ≤ 2622`. Abstract finite algebra only: coverage, persistence and
the uniform gamma/StepOnS assembly (consumer `lean-647421c29819`) are
caller hypotheses, not established here. -/
def c100 (s A : ℕ) : ℤ := 2500 * A - 549 * s

def bindingPairs : List (ℕ × ℕ) :=
  [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2),
   (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3),
   (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5),
   (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5),
   (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]

/-- The 38 binding values `100 * c`, sorted. -/
def cs : List ℤ :=
  [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225,
   -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422,
   608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069,
   2314, 2373, 2559, 2618]

theorem binding_length : bindingPairs.length = 38 ∧ cs.length = 38 := by decide

theorem binding_complete {s A : ℕ} (hs1 : 8 ≤ s) (hs2 : s ≤ 25)
    (hbound : |c100 s A| ≤ 2622) : (s, A) ∈ bindingPairs := by
  have hA : A ≤ 6 := by
    have h1 : c100 s A ≤ 2622 := le_trans (le_abs_self _) hbound
    unfold c100 at h1
    omega
  interval_cases s <;> interval_cases A <;>
    simp [bindingPairs, c100] at hbound ⊢

theorem binding_values : bindingPairs.map (fun p => c100 p.1 p.2) =
    [-1892, 608, -2441, 59, 2559, -490, 2010, -1039, 1461, -1588, 912,
     -2137, 363, -186, 2314, -735, 1765, -1284, 1216, -1833, 667, -2382,
     118, 2618, -431, 2069, -980, 1520, -1529, 971, -2078, 422, -127,
     2373, -676, 1824, -1225, 1275] := by decide

/-- Sorted gaps: only `59` (19), `245` (10), `186` (8) in `c100` units,
i.e. `59/100`, `49/20`, `93/50` for `c`. Min `-2441/100` at `(9,1)`,
max `2618/100 = 1309/50` at `(18,5)`, range `5059/100`. -/
theorem gaps_counter :
    ((List.zipWith (· - ·) cs.tail cs).filter (fun x => x = 59)).length = 19 ∧
    ((List.zipWith (· - ·) cs.tail cs).filter (fun x => x = 245)).length = 10 ∧
    ((List.zipWith (· - ·) cs.tail cs).filter (fun x => x = 186)).length = 8 ∧
    (List.zipWith (· - ·) cs.tail cs).length = 37 := by decide

theorem extremes :
    c100 9 1 = -2441 ∧ c100 18 5 = 2618 ∧ 2618 - (-2441) = 5059 ∧
    ∀ c ∈ cs, -2441 ≤ c ∧ c ≤ 2618 := by decide

/-- Every value has exactly one neighbour at distance `59` (`59/100`)
and none closer: nearest-neighbour distance is constantly `59/100`. -/
theorem nn_constant :
    (∀ c ∈ cs, (cs.filter (fun d => |d - c| = 59)).length = 1) ∧
    (∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → 59 ≤ |d - c|) := by decide

/-- 2nd-nearest-neighbour counters (in `c100` units): `186` for 16 values,
`245` for 21, `304` for 1, characterised by the count of other values at
distance in `(59, v]`. -/
theorem nn2_counter :
    (cs.filter (fun c =>
      1 ≤ (cs.filter (fun d => d ≠ c ∧ 59 < |d - c| ∧ |d - c| ≤ 186)).length)).length = 16 ∧
    (cs.filter (fun c =>
      (cs.filter (fun d => d ≠ c ∧ 59 < |d - c| ∧ |d - c| ≤ 186)).length = 0 ∧
      1 ≤ (cs.filter (fun d => d ≠ c ∧ 59 < |d - c| ∧ |d - c| ≤ 245)).length)).length = 21 ∧
    (cs.filter (fun c =>
      (cs.filter (fun d => d ≠ c ∧ 59 < |d - c| ∧ |d - c| ≤ 245)).length = 0)).length = 1 := by
  decide

/-- 3rd-nearest-neighbour counters: `245` for 31 values, `304` for 6,
`363` for 1, characterised by at most two others strictly inside `v`
and at least three within `v`. -/
theorem nn3_counter :
    (cs.filter (fun c =>
      (cs.filter (fun d => d ≠ c ∧ |d - c| < 245)).length ≤ 2 ∧
      3 ≤ (cs.filter (fun d => d ≠ c ∧ |d - c| ≤ 245)).length)).length = 31 ∧
    (cs.filter (fun c =>
      (cs.filter (fun d => d ≠ c ∧ |d - c| < 304)).length ≤ 2 ∧
      3 ≤ (cs.filter (fun d => d ≠ c ∧ |d - c| ≤ 304)).length ∧
      ¬ ((cs.filter (fun d => d ≠ c ∧ |d - c| < 245)).length ≤ 2 ∧
         3 ≤ (cs.filter (fun d => d ≠ c ∧ |d - c| ≤ 245)).length))).length = 6 ∧
    (cs.filter (fun c =>
      (cs.filter (fun d => d ≠ c ∧ |d - c| < 363)).length ≤ 2 ∧
      3 ≤ (cs.filter (fun d => d ≠ c ∧ |d - c| ≤ 363)).length ∧
      ¬ ((cs.filter (fun d => d ≠ c ∧ |d - c| < 304)).length ≤ 2 ∧
         3 ≤ (cs.filter (fun d => d ≠ c ∧ |d - c| ≤ 304)).length))).length = 1 := by
  decide

/-- Shifted-power integer sums: `1 + c/R = (5245 + 2*c100)/5245`. -/
theorem shiftpow_int :
    (cs.map (fun c => 5245 + 2 * c)).sum = 207452 ∧
    (cs.map (fun c => (5245 + 2 * c) ^ 2)).sum = 1485175230 ∧
    (cs.map (fun c => (5245 + 2 * c) ^ 3)).sum = 11951924830244 := by decide

theorem shiftpow_rat :
    (cs.map (fun c : ℤ => (1 + (c : ℚ) / 100 / (1049 / 40)))).sum = 207452 / 5245 ∧
    (cs.map (fun c : ℤ => (1 + (c : ℚ) / 100 / (1049 / 40)) ^ 2)).sum
      = 297035046 / 5502005 ∧
    (cs.map (fun c : ℤ => (1 + (c : ℚ) / 100 / (1049 / 40)) ^ 3)).sum
      = 11951924830244 / 144290081125 := by
  have h1 : ∀ c : ℤ, (1 + (c : ℚ) / 100 / (1049 / 40)) = (5245 + 2 * (c : ℚ)) / 5245 := by
    intro c; field_simp; ring
  have gen : ∀ (l : List ℤ) (k : ℕ),
      (l.map (fun c : ℤ => ((5245 + 2 * (c : ℚ)) / 5245) ^ k)).sum
        = (((l.map (fun c => (5245 + 2 * c) ^ k)).sum : ℤ) : ℚ) / (5245 : ℚ) ^ k := by
    intro l k
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [div_pow, Int.cast_add, add_div]
      congr 1
      push_cast
      ring
  simp only [h1]
  rw [show (cs.map (fun c : ℤ => ((5245 + 2 * (c : ℚ)) / 5245)))
        = cs.map (fun c : ℤ => ((5245 + 2 * (c : ℚ)) / 5245) ^ 1) by simp only [pow_one]]
  rw [gen cs 1, gen cs 2, gen cs 3]
  obtain ⟨s1, s2, s3⟩ := shiftpow_int
  rw [show (cs.map (fun c => (5245 + 2 * c) ^ 1))
        = cs.map (fun c => 5245 + 2 * c) by simp only [pow_one], s1, s2, s3]
  norm_num

set_option maxRecDepth 16384 in
/-- Ordered-pair sum/difference threshold counts (1444 ordered pairs).
Thresholds in `c100` units: `> 0`, `> R/2` i.e. `≥ 1312`, `> R` i.e.
`≥ 2623`, `> 3R/2` i.e. `≥ 3934`, `> 2R` i.e. `≥ 5246`. -/
theorem pair_counts :
    ((cs.product cs).filter (fun p => 0 < p.1 + p.2)).length = 762 ∧
    ((cs.product cs).filter (fun p => 1312 ≤ p.1 + p.2)).length = 463 ∧
    ((cs.product cs).filter (fun p => 2623 ≤ p.1 + p.2)).length = 216 ∧
    ((cs.product cs).filter (fun p => 3934 ≤ p.1 + p.2)).length = 60 ∧
    ((cs.product cs).filter (fun p => 1312 ≤ |p.1 - p.2|)).length = 834 ∧
    ((cs.product cs).filter (fun p => 2623 ≤ |p.1 - p.2|)).length = 360 ∧
    ((cs.product cs).filter (fun p => 3934 ≤ |p.1 - p.2|)).length = 88 ∧
    ((cs.product cs).filter (fun p => 5246 ≤ |p.1 - p.2|)).length = 0 := by
  decide

set_option maxRecDepth 16384 in
/-- Mean ordered-pair sum `4071/1900` and mean absolute pair difference
`1268889/72200`, via the integer totals. -/
theorem pair_means_int :
    ((cs.product cs).map (fun p => p.1 + p.2)).sum = 309396 ∧
    ((cs.product cs).map (fun p => |p.1 - p.2|)).sum = 2537778 ∧
    (cs.product cs).length = 1444 := by decide

/-- Per-`s` straddle: 2 binding values for each `s = 8..25` except
`s = 9, 18` with 3; every `s` has a positive and a negative value;
`A ∈ 1..6` throughout. -/
theorem per_s_straddle :
    (∀ s ∈ List.range' 8 18,
      (bindingPairs.filter (fun p => p.1 = s)).length = if s = 9 ∨ s = 18 then 3 else 2) ∧
    (∀ s ∈ List.range' 8 18,
      (∃ p ∈ bindingPairs, p.1 = s ∧ 0 < c100 p.1 p.2) ∧
      (∃ p ∈ bindingPairs, p.1 = s ∧ c100 p.1 p.2 < 0)) ∧
    (∀ p ∈ bindingPairs, 1 ≤ p.2 ∧ p.2 ≤ 6) := by decide

/-- Median of `c` is `177/200` (mean of 19th/20th sorted values
`59/100`, `118/100`); trimmed integer sums dropping `k` from each tail,
`k = 0..9`, giving trimmed means all strictly between `1` and `6/5`. -/
theorem median_trim :
    cs[18]? = some 59 ∧ cs[19]? = some 118 ∧
    (List.range 10).map (fun k => (cs.drop k |>.take (38 - 2 * k)).sum)
      = [4071, 3894, 3717, 3481, 3245, 3068, 2891, 2655, 2419, 2183] := by
  decide

theorem trimmed_means_bounds :
    ∀ k ∈ List.range 10,
      (1 : ℚ) < ((cs.drop k |>.take (38 - 2 * k)).sum : ℚ) / (100 * (38 - 2 * k)) ∧
      ((cs.drop k |>.take (38 - 2 * k)).sum : ℚ) / (100 * (38 - 2 * k)) < 6 / 5 := by
  have hint : ∀ k ∈ List.range 10,
      100 * (38 - 2 * k : ℤ) < (cs.drop k |>.take (38 - 2 * k)).sum ∧
      5 * (cs.drop k |>.take (38 - 2 * k)).sum < 600 * (38 - 2 * k : ℤ) := by
    decide
  intro k hk
  obtain ⟨h1, h2⟩ := hint k hk
  have hk10 : k < 10 := List.mem_range.mp hk
  have hkq : (k : ℚ) < 10 := by exact_mod_cast hk10
  have hpos : (0 : ℚ) < 100 * (38 - 2 * k) := by linarith
  have h1q : (100 : ℚ) * (38 - 2 * k)
      < ((cs.drop k |>.take (38 - 2 * k)).sum : ℚ) := by exact_mod_cast h1
  have h2q : (5 : ℚ) * ((cs.drop k |>.take (38 - 2 * k)).sum : ℚ)
      < 600 * (38 - 2 * k) := by exact_mod_cast h2
  constructor
  · rw [lt_div_iff₀ hpos]; linarith [h1q]
  · rw [div_lt_iff₀ hpos]; linarith [h2q]

end CollatzConjecture.BindingGapsNN
