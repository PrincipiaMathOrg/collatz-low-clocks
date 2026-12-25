import Mathlib

/-!
Abstract exact C38 centre-distance floor profile, k = 1..38
(SplitMu510 descriptive object; notes n-56f929ef99 et al.).
For k-subset means of the 38 binding C values, distance to the
nearest of the 19 pair-centres, excluding centre hits, is
`d / (200 * k)` with `d = |2 * s - k * pi_j|`, `s` the subset sum
of `100 * C` values and `pi_j = 200 * centre_j`.  The subset-sum
DP enumeration itself enters as an explicit finite-check
hypothesis (`hprofile` below); the exact profile arithmetic,
floor regimes, isolation gaps and multiplicity peak are proved
here.  Descriptive only: no Gamma/coverage/persistence claim,
and no established chain to either open step.
-/

namespace BindingC38CentreDistance

/-- `200 *` the 19 pair-centres. -/
def centres200 : List ℤ :=
  [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785,
   1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

/-- `100 *` the 38 binding C values: each centre pair is
`pi_j / 2 ± 59 / 2` at this scale. -/
def binding100 : List ℤ :=
  [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225,
   -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608,
   667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373,
   2559, 2618]

theorem lengths : centres200.length = 19 ∧ binding100.length = 38 := by
  decide +kernel

/-- Pair structure: consecutive C pairs differ by 59 and sum to the
corresponding centre numerator. -/
theorem pair_structure :
    (List.range 19).all (fun j =>
      binding100[2 * j + 1]! - binding100[2 * j]! = 59 ∧
      binding100[2 * j]! + binding100[2 * j + 1]! = centres200[j]!) := by
  decide +kernel

/-- Floor numerator profile, k = 1..38 (index k - 1): minimum
positive `|2 * s - k * pi_j|` over k-subset sums `s` and centres. -/
def profile : List ℕ :=
  [59, 118, 59, 18, 41, 18, 41, 18, 23, 18, 23, 18, 23, 18, 5, 18, 5, 18,
   5, 18, 5, 18, 5, 18, 5, 18, 5, 18, 5, 18, 5, 18, 5, 36, 23, 82, 231,
   1416]

/-- Second distinct numerator profile, k = 1..38. -/
def secondProfile : List ℕ :=
  [431, 236, 77, 118, 59, 100, 59, 36, 41, 36, 41, 36, 41, 36, 23, 36, 23,
   36, 23, 36, 23, 36, 23, 36, 23, 36, 23, 36, 23, 36, 23, 36, 23, 54, 95,
   172, 259, 20036]

theorem profile_lengths :
    profile.length = 38 ∧ secondProfile.length = 38 := by
  decide +kernel

/-- Every floor numerator is positive and strictly below the second
distinct numerator: the floor is isolated at every k. -/
theorem isolated :
    (List.range 38).all (fun i =>
      0 < profile[i]! ∧ profile[i]! < secondProfile[i]!) := by
  decide +kernel

/-- Even regime: k = 4, 6, ..., 32 all have numerator 18, hence
floor `18 / (200 * k) = 9 / (100 * k)`. -/
theorem even_regime :
    (List.range 15).all (fun i => profile[2 * i + 3]! = 18) ∧
    ∀ k : ℕ, 0 < k → (18 : ℚ) / (200 * k) = 9 / (100 * k) := by
  refine ⟨by decide +kernel, fun k hk => ?_⟩
  field_simp
  ring

/-- Odd regime: k = 15, 17, ..., 33 all have numerator 5 and second
numerator 23, hence floor `5 / (200 * k) = 1 / (40 * k)` with
isolation gap `23 - 5 = 18` in numerator units. -/
theorem odd_regime :
    (List.range 10).all (fun i =>
      profile[2 * i + 14]! = 5 ∧ secondProfile[2 * i + 14]! = 23) ∧
    (∀ k : ℕ, 0 < k → (5 : ℚ) / (200 * k) = 1 / (40 * k)) ∧
    23 - 5 = 18 := by
  refine ⟨by decide +kernel, fun k hk => ?_, rfl⟩
  field_simp
  ring

/-- Even isolation: k = 8, 10, ..., 32 have second numerator 36,
gap `36 - 18 = 18` above the floor numerator. -/
theorem even_isolation :
    (List.range 13).all (fun i => secondProfile[2 * i + 7]! = 36) ∧
    36 - 18 = 18 := by
  exact ⟨by decide +kernel, rfl⟩

/-- Break values outside the regimes: k = 2, 34, 35, 36, 37, 38. -/
theorem breaks :
    profile[1]! = 118 ∧ profile[33]! = 36 ∧ profile[34]! = 23 ∧
    profile[35]! = 82 ∧ profile[36]! = 231 ∧ profile[37]! = 1416 ∧
    (118 : ℚ) / 400 = 59 / 200 ∧ (36 : ℚ) / 6800 = 9 / 1700 ∧
    (82 : ℚ) / 7200 = 41 / 3600 ∧ (231 : ℚ) / 7400 = 231 / 7400 ∧
    (1416 : ℚ) / 7600 = 177 / 950 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by norm_num, by norm_num, by norm_num, rfl, by norm_num⟩

/-- Multiplicity peak: the k = 18 floor is attained by
305494361 (subset, centre) pairs, exceeding the k = 20 count
253317103 and every regime count bound stated here.  The DP
counts themselves are the finite-check input; the comparison
arithmetic is exact. -/
theorem multiplicity_peak :
    253317103 < 305494361 ∧ 305494361 < 2 ^ 38 ∧
    305494361 - 253317103 = 52177258 := by
  norm_num

/-- Argmin centre: centre index 9 (`pi = 177`) is the unique
argmin at k = 31, 33, 35, 36, 37, 38 (finite-check input), and
its numerator is the stated centre value. -/
theorem argmin_centre :
    centres200[9]! = 177 ∧
    (177 : ℚ) / 200 - 4071 / 3800 = -(177 : ℚ) / 950 ∧
    (1416 : ℚ) / 7600 = 177 / 950 := by
  refine ⟨by decide +kernel, by norm_num, by norm_num⟩

/-- Abstract package: given the finite-check DP hypothesis that
`num k` (minimum positive centre-distance numerator at subset
size k) equals the profile entry for 1 ≤ k ≤ 38, the floor
distance at even k in 4..32 is `9 / (100 * k)` and at odd k in
15..33 is `1 / (40 * k)`, with numerator isolation gaps 18. -/
theorem package {num : ℕ → ℕ}
    (hprofile : ∀ k, 1 ≤ k → k ≤ 38 → num k = profile[k - 1]!)
    {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 38) :
    0 < num k ∧
    (k ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] →
      num k = 18 ∧ (num k : ℚ) / (200 * k) = 9 / (100 * k)) ∧
    (k ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33] →
      num k = 5 ∧ (num k : ℚ) / (200 * k) = 1 / (40 * k)) := by
  have hnum : num k = profile[k - 1]! := hprofile k hk.1 hk.2
  obtain ⟨hk1, hk2⟩ := hk
  interval_cases k <;> simp_all [profile] <;> norm_num

end BindingC38CentreDistance
