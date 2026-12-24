import Mathlib.Tactic

set_option maxRecDepth 10000

/-!
# Binding parity-phase / residues59 / antipodal / central / mod34

Abstract exact finite algebra for `c(s,A) = 25*A - 549*s/100`,
`s in [8,25]`, `A in [0,s]`, `R = 1049/40`, binding `|c| <= R`
(38 pairs). Integer-scaled: `c100 = 100*c`, strata sums are `100*sum`,
`pm200 = 200*pm`, antipodal products scaled by `40000`.
Persistence/Gamma/coverage are NOT established; consumer lean-647421c29819.
-/

namespace BindingParityPhase

@[reducible] def c100 (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

@[reducible] def allPairs : List (ℕ × ℕ) :=
  (List.range 18).flatMap fun i =>
    let s := i + 8
    (List.range (s + 1)).map fun A => (s, A)

@[reducible] def bindingPairs : List (ℕ × ℕ) :=
  allPairs.filter fun p => |c100 p| ≤ 2622

theorem bindingPairs_eq : bindingPairs = [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] := by decide
theorem binding_length : bindingPairs.length = 38 := by decide

@[reducible] def sortedC100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

/-- Sorted binding values: completeness by permutation of mapped pairs. -/
theorem sortedC100_perm :
    (bindingPairs.map c100).Perm sortedC100 := by decide

/-- (count, 100*sum, positive count) strata by a key mod m. -/
@[reducible] def strata (key : ℕ × ℕ → ℕ) (m : ℕ) : List (ℕ × ℤ × ℕ) :=
  (List.range m).map fun r =>
    let sel := bindingPairs.filter fun p => key p % m = r
    (sel.length, (sel.map c100).sum, (sel.filter fun p => 0 < c100 p).length)

theorem strata_s_mod2 : strata (fun p => p.1) 2 = [(19, 2006, 10), (19, 2065, 10)] := by decide
theorem strata_sA_mod2 : strata (fun p => p.1 + p.2) 2 = [(19, 2006, 10), (19, 2065, 10)] := by decide
theorem parity_phase_equal :
    strata (fun p => p.1 + p.2) 2 = strata (fun p => p.1) 2 := by decide
theorem strata_s_mod3 : strata (fun p => p.1) 3 = [(14, 1475, 8), (12, -290, 6), (12, 2886, 6)] := by decide
theorem strata_A_mod3 : strata (fun p => p.2) 3 = [(13, 6357, 8), (11, -3271, 5), (14, 985, 7)] := by decide
theorem strata_s_mod4 : strata (fun p => p.1) 4 = [(10, -340, 5), (11, -3271, 6), (9, 2346, 5), (8, 5336, 4)] := by decide
theorem strata_A_mod4 : strata (fun p => p.2) 4 = [(9, 1062, 5), (10, 1239, 5), (9, 885, 5), (10, 885, 5)] := by decide

/-- Pair gaps in sorted order are all 59 (i.e. 59/100 unscaled). -/
theorem pair_gaps :
    (List.range 19).map (fun k => sortedC100[2*k+1]! - sortedC100[2*k]!)
      = List.replicate 19 59 := by decide

theorem residues59_counts :
    (List.range 59).map (fun r =>
      (sortedC100.filter fun c => c % 59 = (r : ℤ)).length)
      = [2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0] := by
  decide

@[reducible] def pm200 : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

theorem pm200_eq :
    pm200 = (List.range 19).map (fun k => sortedC100[2*k]! + sortedC100[2*k+1]!) := by
  decide

/-- Antipodal products pm[k]*pm[18-k], scaled by 40000. -/
theorem antipodal_products :
    (List.range 10).map (fun k => pm200[k]! * pm200[18-k]!) = [-24968671, -19755705, -15194275, -11186913, -7479329, -5029329, -2656913, -1174275, -245705, 31329] := by
  decide

theorem antipodal_nine_negative :
    ((List.range 9).map (fun k => pm200[k]! * pm200[18-k]!)).all (· < 0) = true := by
  decide

theorem centre_product : pm200[9]! * pm200[9]! = 31329 := by decide

/-- |antipodal product| strictly decreasing toward centre (scaled). -/
theorem antipodal_abs_decreasing :
    (List.range 9).all (fun k =>
      |pm200[k+1]! * pm200[17-k]!| < |pm200[k]! * pm200[18-k]!|) = true := by
  decide

/-- Central counts |c| <= j*R/8 for j=1..8; cleared: 16*|c100| <= 5245*j. -/
theorem central_counts :
    (List.range 8).map (fun j =>
      (sortedC100.filter fun c => 16 * |c| ≤ 5245 * ((j : ℤ) + 1)).length)
      = [4, 9, 15, 20, 24, 28, 32, 38] := by decide

theorem cube_sum : (sortedC100.map fun c => c ^ 3).sum = 27587327793 := by decide

theorem smallest_abs :
    (sortedC100.filter fun c => |c| ≤ 59).length = 1 ∧
    (sortedC100.filter fun c => |c| ≤ 118).length = 2 ∧
    (sortedC100.filter fun c => |c| ≤ 127).length = 3 ∧
    (59 : ℤ) ∈ sortedC100.map (fun c => |c|) ∧
    (118 : ℤ) ∈ sortedC100.map (fun c => |c|) ∧
    (127 : ℤ) ∈ sortedC100.map (fun c => |c|) := by
  decide

end BindingParityPhase
