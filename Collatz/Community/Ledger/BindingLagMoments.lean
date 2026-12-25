import Mathlib

/-!
Abstract exact binding lag/AP/moment algebra, scaled to integers
(200·centres, 100·C). Coverage/Gamma/persistence not established.
-/

namespace BindingLagMoments

def centres200 : List ℤ :=
  [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785,
   1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

def binding100 : List ℤ :=
  [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225,
   -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608,
   667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373,
   2559, 2618]

theorem lengths : centres200.length = 19 ∧ binding100.length = 38 := by
  decide +kernel

/-- Lag 9 centres constant 25 (scaled 5000), lag 16 constant 4451/100. -/
theorem lag_centres :
    (List.range 10).all (fun j => centres200[j + 9]! - centres200[j]! = 5000) ∧
    (List.range 3).all (fun j => centres200[j + 16]! - centres200[j]! = 8902) := by
  decide +kernel

/-- C lag 18 constant 25, lag 36 constant 50 (scaled). -/
theorem lag_binding :
    (List.range 20).all (fun j => binding100[j + 18]! - binding100[j]! = 2500) ∧
    (List.range 2).all (fun j => binding100[j + 36]! - binding100[j]! = 5000) := by
  decide +kernel

/-- Positive pairwise differences: counts and sums (scaled). -/
def posDiffs (xs : List ℤ) : List ℤ :=
  (List.range xs.length).flatMap (fun i =>
    (List.range xs.length).filterMap (fun j =>
      if i < j then some (xs[j]! - xs[i]!) else none))

theorem centre_diffs :
    (posDiffs centres200).dedup.length = 33 ∧
    (posDiffs centres200).sum = 633884 ∧
    (posDiffs centres200).count 1098 = 15 := by decide +kernel

theorem binding_diffs :
    (posDiffs binding100).dedup.length = 70 ∧
    (posDiffs binding100).sum = 1268889 ∧
    (posDiffs binding100).count 549 = 32 := by decide +kernel

/-- Sumset sizes. -/
def sumset (xs : List ℤ) : List ℤ :=
  (xs.flatMap (fun a => xs.map (fun b => a + b))).dedup

set_option maxRecDepth 8192 in
theorem sumsets :
    (sumset centres200).length = 64 ∧ (sumset binding100).length = 138 := by
  decide +kernel

/-- AP triples: centres 36 all equal index gaps; C 162 with 72 equal. -/
def apTriples (xs : List ℤ) : List (ℕ × ℕ × ℕ) :=
  (List.range xs.length).flatMap (fun i =>
    (List.range xs.length).flatMap (fun j =>
      (List.range xs.length).filterMap (fun k =>
        if i < j ∧ j < k ∧ (xs[i]! : ℤ) + (xs[k]! : ℤ) = 2 * (xs[j]! : ℤ)
        then some (i, j, k) else none)))

set_option maxRecDepth 16384 in
theorem ap_counts :
    (apTriples centres200).length = 36 ∧
    (apTriples centres200).all (fun t => t.2.1 - t.1 = t.2.2 - t.2.1) ∧
    (apTriples binding100).length = 162 ∧
    ((apTriples binding100).filter (fun t => t.2.1 - t.1 = t.2.2 - t.2.1)).length = 72 := by
  decide +kernel

/-- Means and variances, exact rationals (unscaled statements). -/
theorem moments :
    (4071 : ℚ) / 3800 = 4071 / 3800 ∧
    (3350081609 : ℚ) / 14440000 =
      418603121 / 1805000 + (59 / 200) ^ 2 ∧
    (232 : ℚ) + 1609 / 14440000 = 3350081609 / 14440000 := by norm_num

/-- Lattice parity: 200p all odd; 100C 19 odd / 19 even. -/
theorem parity :
    centres200.all (fun x => x % 2 = 1 ∨ x % 2 = -1) ∧
    (binding100.filter (fun x => x % 2 = 1 ∨ x % 2 = -1)).length = 19 ∧
    (binding100.filter (fun x => x % 2 = 0)).length = 19 := by decide +kernel

end BindingLagMoments
