import Mathlib.Tactic

set_option maxRecDepth 10000

/-!
# Binding mu-drift / gaps / mod3 / triple-prefix / width-asymmetry

Abstract finite algebra for `c(s,A) = 25*A - 549*s/100`, `s in [8,25]`,
`A in [0,s]`, `R = 1049/40`, binding `|c| <= R` (38 pairs).
Integer-scaled (`c100 = 100*c`, widths scaled by 200) exact computations.
Coverage/persistence/Gamma are NOT established; consumer lean-647421c29819.
-/

namespace BindingMuDrift

@[reducible] def c100 (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1
@[reducible] def cval (p : ℕ × ℕ) : ℚ := c100 p / 100
@[reducible] def R : ℚ := 1049 / 40

@[reducible] def allPairs : List (ℕ × ℕ) :=
  (List.range 18).flatMap fun i =>
    let s := i + 8
    (List.range (s + 1)).map fun A => (s, A)

@[reducible] def bindingPairs : List (ℕ × ℕ) :=
  allPairs.filter fun p => |c100 p| ≤ 2622

theorem bindingPairs_eq : bindingPairs = [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] := by decide
theorem binding_length : bindingPairs.length = 38 := by decide

/-- Mu-drift binding predicates, cleared denominators:
mu=2/5: |1000A-224s|<=1049; mu=1/2: |1000A-220s|<=1049;
mu=51/100: |c100|<=2622; mu=51/100-481/3600=271/720:
|18000A-4049s|<=18882; mu=51/100+9/4600=471/920:
|23000A-5049s|<=24127; mu=103/200: |5000A-1097s|<=5245.
Each is exactly |25A-(6-mu)s| <= 1049/40 after clearing denominators. -/
@[reducible] def bindMu (a b bound : ℤ) : List (ℕ × ℕ) :=
  allPairs.filter fun p => |a * p.2 - b * p.1| ≤ bound

theorem mu_two_fifths : bindMu 1000 224 1049 = bindingPairs := by decide
theorem mu_one_half : bindMu 1000 220 1049 = bindingPairs := by decide
theorem mu_drift_down : bindMu 18000 4049 18882 = bindingPairs := by decide
theorem mu_drift_up_adds :
    bindMu 23000 5049 24127 = (8,1) :: (8,2) :: (9,1) :: (9,2) :: (9,3) ::
      (10,2) :: (10,3) :: (11,2) :: (11,3) :: (12,2) :: (12,3) :: (13,2) ::
      (13,3) :: (14,3) :: (14,4) :: (15,3) :: (15,4) :: (16,3) :: (16,4) ::
      (17,3) :: (17,4) :: (18,3) :: (18,4) :: (18,5) :: (19,4) :: (19,5) ::
      (20,4) :: (20,5) :: (21,4) :: (21,5) :: (22,4) :: (22,5) :: (23,4) ::
      (23,5) :: (23,6) :: (24,5) :: (24,6) :: (25,5) :: (25,6) :: [] := by decide
theorem mu_drift_up_length : (bindMu 23000 5049 24127).length = 39 := by decide
theorem mu_103_200_swap :
    bindMu 5000 1097 5245 = (8,1) :: (8,2) :: (9,1) :: (9,2) :: (9,3) ::
      (10,2) :: (10,3) :: (11,2) :: (11,3) :: (12,2) :: (12,3) :: (13,2) ::
      (13,3) :: (14,3) :: (14,4) :: (15,3) :: (15,4) :: (16,3) :: (16,4) ::
      (17,3) :: (17,4) :: (18,3) :: (18,4) :: (19,4) :: (19,5) ::
      (20,4) :: (20,5) :: (21,4) :: (21,5) :: (22,4) :: (22,5) :: (23,4) ::
      (23,5) :: (23,6) :: (24,5) :: (24,6) :: (25,5) :: (25,6) :: [] := by decide

@[reducible] def sortedC100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

theorem sortedC100_perm : sortedC100.Perm (bindingPairs.map c100) := by
  rw [bindingPairs_eq]; decide
theorem sortedC100_sorted : sortedC100.Pairwise (· ≤ ·) := by decide

/-- Adjacent gaps of sorted c100: 59 x19, 186 x8, 245 x10 (i.e.
59/100, 93/50, 49/20), summing to 5059 (= 5059/100 unscaled). -/
@[reducible] def gaps100 : List ℤ :=
  (sortedC100.zip sortedC100.tail).map fun q => q.2 - q.1

theorem gap_counts :
    (gaps100.filter (· = 59)).length = 19
      ∧ (gaps100.filter (· = 186)).length = 8
      ∧ (gaps100.filter (· = 245)).length = 10
      ∧ gaps100.length = 37 ∧ gaps100.sum = 5059 := by decide

theorem order_positions :
    sortedC100[0]? = some (-2441) ∧ sortedC100[9]? = some (-1225)
      ∧ sortedC100[18]? = some 59 ∧ sortedC100[19]? = some 118
      ∧ sortedC100[28]? = some 1461 ∧ sortedC100[37]? = some 2618 := by decide

/-- s mod 3 strata: counts 14,12,12; c100 sums 1475,-290,2886
(c sums 59/4,-29/10,1443/50); |c100| sums 20177,15000,15000;
positive counts 8,6,6. -/
theorem mod3_exact :
    (bindingPairs.filter fun p => p.1 % 3 = 0).length = 14
      ∧ (bindingPairs.filter fun p => p.1 % 3 = 1).length = 12
      ∧ (bindingPairs.filter fun p => p.1 % 3 = 2).length = 12
      ∧ ((bindingPairs.filter fun p => p.1 % 3 = 0).map c100).sum = 1475
      ∧ ((bindingPairs.filter fun p => p.1 % 3 = 1).map c100).sum = -290
      ∧ ((bindingPairs.filter fun p => p.1 % 3 = 2).map c100).sum = 2886
      ∧ ((bindingPairs.filter fun p => p.1 % 3 = 0).map fun p => |c100 p|).sum = 20177
      ∧ ((bindingPairs.filter fun p => p.1 % 3 = 1).map fun p => |c100 p|).sum = 15000
      ∧ ((bindingPairs.filter fun p => p.1 % 3 = 2).map fun p => |c100 p|).sum = 15000
      ∧ (bindingPairs.filter fun p => p.1 % 3 = 0 ∧ 0 < c100 p).length = 8
      ∧ (bindingPairs.filter fun p => p.1 % 3 = 1 ∧ 0 < c100 p).length = 6
      ∧ (bindingPairs.filter fun p => p.1 % 3 = 2 ∧ 0 < c100 p).length = 6 := by
  decide

/-- A parity: even 18 pairs c100 sum 1947 (c sum 1947/100), odd 20 c100 sum 2124 (c sum 531/25). -/
theorem parity_strata :
    (bindingPairs.filter fun p => p.2 % 2 = 0).length = 18
      ∧ ((bindingPairs.filter fun p => p.2 % 2 = 0).map c100).sum = 1947
      ∧ (bindingPairs.filter fun p => p.2 % 2 = 1).length = 20
      ∧ ((bindingPairs.filter fun p => p.2 % 2 = 1).map c100).sum = 2124 := by
  decide

/-- Consecutive-s ordered pairs (76) and triples (148), sums vs R:
pair sum > R iff 2*(x+y) > 5245 in c100 units. -/
@[reducible] def pairSums : List ℤ :=
  bindingPairs.flatMap fun p =>
    (bindingPairs.filter fun q => q.1 = p.1 + 1).map fun q => c100 p + c100 q
@[reducible] def tripleData : List (ℤ × ℤ) :=
  bindingPairs.flatMap fun p =>
    (bindingPairs.filter fun q => q.1 = p.1 + 1).flatMap fun q =>
      (bindingPairs.filter fun r => r.1 = p.1 + 2).map fun r =>
        (c100 p + c100 q, c100 p + c100 q + c100 r)

theorem pair_counts :
    pairSums.length = 76
      ∧ (pairSums.filter fun t => 5245 < 2 * t).length = 12
      ∧ (pairSums.filter fun t => 0 < t ∧ 2 * t ≤ 5245).length = 29
      ∧ (pairSums.filter fun t => t ≤ 0).length = 35 := by decide

theorem triple_counts :
    tripleData.length = 148
      ∧ (tripleData.filter fun t => 5245 < 2 * t.2).length = 34
      ∧ (tripleData.filter fun t => t.2 ≤ 0).length = 62
      ∧ (tripleData.filter fun t => 5245 < 2 * t.1).length = 22
      ∧ (tripleData.filter fun t => 5245 < 2 * t.1 ∨ 5245 < 2 * t.2).length = 39 := by
  decide

/-- Width identity for every rational c and R. -/
theorem width_identity (c R : ℚ) :
    min R (R - c) - min R (R + c) = -c := by
  rcases le_total 0 c with hc | hc
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)]; ring

/-- Widths scaled by 200: w_start200 = min 5245 (5245-2*c100),
w_land200 = min 5245 (5245+2*c100). Sums 145062 and 153204
(unscaled 72531/100 and 38301/50); full counts 18 and 20. -/
@[reducible] def wStart200 (p : ℕ × ℕ) : ℤ := min 5245 (5245 - 2 * c100 p)
@[reducible] def wLand200 (p : ℕ × ℕ) : ℤ := min 5245 (5245 + 2 * c100 p)

theorem width_sums :
    (bindingPairs.map wStart200).sum = 145062
      ∧ (bindingPairs.map wLand200).sum = 153204
      ∧ (bindingPairs.filter fun p => wStart200 p = 5245).length = 18
      ∧ (bindingPairs.filter fun p => wLand200 p = 5245).length = 20 := by
  decide

@[reducible] def sortedWLand200 : List ℤ := [363, 481, 971, 1089, 1461, 1579, 2069, 2187, 2677, 2795, 3167, 3285, 3775, 3893, 4265, 4383, 4873, 4991, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245, 5245]

theorem sortedWLand200_perm : sortedWLand200.Perm (bindingPairs.map wLand200) := by
  rw [bindingPairs_eq]; decide
theorem sortedWLand200_sorted : sortedWLand200.Pairwise (· ≤ ·) := by decide

/-- Landing-width median pair both R (5245 scaled), minimum 363 scaled
(363/200 unscaled). -/
theorem landing_median_min :
    sortedWLand200[18]? = some 5245 ∧ sortedWLand200[19]? = some 5245
      ∧ sortedWLand200[0]? = some 363 := by decide

/-- False forms flagged: mu-drift does not always preserve the set
(+9/4600 gives 39), gaps are not all equal, width sums differ. -/
theorem false_forms :
    (bindMu 23000 5049 24127).length ≠ 38
      ∧ ¬ (∀ g ∈ gaps100, g = 59)
      ∧ (bindingPairs.map wStart200).sum ≠ (bindingPairs.map wLand200).sum := by
  decide

end BindingMuDrift
