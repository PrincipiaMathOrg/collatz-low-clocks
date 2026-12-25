import Mathlib

namespace CollatzConjecture.BindingQuadKMeans

/-!
Abstract exact-rational finite algebra for the SplitMu510 binding
dictionary: `c(s,A) = 25A - (549/100)s`, binding `|c| <= 1049/40`,
38 sorted C values, 19 centres `p_j` (disjoint consecutive-pair
midpoints).  Computations are scaled to integers: `P200 = 200 * p_j`,
`C100 = 100 * C`.  k-means use distinct-index subsets of centres;
weighted means use ordered distinct centre pairs; midpoints/graphs
use unordered distinct pairs.  Persistence/Gamma/coverage are NOT
established; no Collatz identification.  All stated values were
exact-verified in Python Fractions before drafting.  Correction:
the part text's "antipodal mean pairs zero" does not hold for
centred antipodal pairs `p_i + p_{18-i} - 2*mean`, whose exact
values are `-177/475` and `413/1900` (formalized below); the
`59/(100k)` miss floor is false for k=6,7, as the part flags.
-/

def P200 : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]
def C100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

/-- Dedup via fold into the (small) distinct list. -/
def dedupFast (l : List ℤ) : List ℤ :=
  l.foldl (fun acc x => if x ∈ acc then acc else x :: acc) []

/-- Merge two sum-sorted `(sum, count)` tables, adding counts on
equal sums. -/
def mergeCountsFuel : ℕ → List (ℤ × ℕ) → List (ℤ × ℕ) → List (ℤ × ℕ)
  | 0, xs, _ => xs
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, (a, ca) :: xs, (b, cb) :: ys =>
    if a < b then (a, ca) :: mergeCountsFuel fuel xs ((b, cb) :: ys)
    else if b < a then (b, cb) :: mergeCountsFuel fuel ((a, ca) :: xs) ys
    else (a, ca + cb) :: mergeCountsFuel fuel xs ys

def mergeCounts (xs ys : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  mergeCountsFuel (xs.length + ys.length) xs ys

/-- DP tables by subset size: `tables[k]` is the sum-sorted list of
`(200 * subset sum, number of distinct-index k-subsets)` over the
centres processed so far.  One step either skips or takes centre
`p`, merging the shifted `(k-1)`-table into the `k`-table. -/
def dpStep (tables : List (List (ℤ × ℕ))) (p : ℤ) :
    List (List (ℤ × ℕ)) :=
  (List.range 8).map fun k =>
    if k = 0 then tables[0]?.getD []
    else mergeCounts (tables[k]?.getD [])
      ((tables[k - 1]?.getD []).map fun e => (e.1 + p, e.2))

def dpFinal : List (List (ℤ × ℕ)) :=
  P200.foldl dpStep [[(0, 1)], [], [], [], [], [], [], []]

/-- Miss numerator for a k-sum: `200k *` distance from mean to
nearest centre. -/
def missNum (k : ℕ) (s : ℤ) : ℤ :=
  (P200.map fun p => |s - (k : ℤ) * p|).foldl min 100000000

/-- Quad census from the DP table: total, distinct, hits,
miss-distribution counts for numerators
`[0,118,236,254,354,372,490,608,726,744,844,862,980,1098,1216]`
(distances over 800). -/
def quadStat : ℕ × ℕ × ℕ × List ℕ :=
  let t := dpFinal[4]?.getD []
  (t.foldl (fun a e => a + e.2) 0, t.length,
   t.foldl (fun a e => if missNum 4 e.1 = 0 then a + e.2 else a) 0,
   [0, 118, 236, 254, 354, 372, 490, 608, 726, 744, 844, 862, 980, 1098, 1216].map
     fun m => t.foldl (fun a e => if missNum 4 e.1 = m then a + e.2 else a) 0)

theorem quad_means :
    quadStat = (3876, 161, 245,
      [245, 475, 247, 67, 9, 390, 482, 480, 411, 7, 90, 205, 253, 271, 244]) := by
  decide +kernel

/-- k-mean census from the DP table: total, distinct, hits, count
at miss floor numerator `f`, and whether every miss is `0` or `≥ f`. -/
def kStat (k : ℕ) (f : ℤ) : ℕ × ℕ × ℕ × ℕ × Bool :=
  let t := dpFinal[k]?.getD []
  (t.foldl (fun a e => a + e.2) 0, t.length,
   t.foldl (fun a e => if missNum k e.1 = 0 then a + e.2 else a) 0,
   t.foldl (fun a e => if missNum k e.1 = f then a + e.2 else a) 0,
   t.all fun e => decide (missNum k e.1 = 0 ∨ f ≤ missNum k e.1))

theorem k_means_5 : kStat 5 118 = (11628, 209, 429, 990, true) := by
  decide +kernel

theorem k_means_6 : kStat 6 18 = (27132, 253, 616, 1, true) := by
  decide +kernel

theorem k_means_7 : kStat 7 18 = (50388, 289, 737, 32, true) := by
  decide +kernel

/-- Unordered distinct index pairs. -/
def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if i < j then some (i, j) else none

def pAt (i : ℕ) : ℤ := P200[i]?.getD 0
def cAt (i : ℕ) : ℤ := C100[i]?.getD 0

/-- C pair midpoint sums `100 * (a + b)`; midpoint `(a+b)/200`. -/
def cMidSums : List ℤ := (pairs 38).map fun ij => cAt ij.1 + cAt ij.2

/-- Miss numerator `200 *` distance from C midpoint to nearest C. -/
def cMidMiss (s : ℤ) : ℤ :=
  (C100.map fun c => |s - 2 * c|).foldl min 100000000

theorem c_midpoints :
    cMidSums.length = 703 ∧ (dedupFast cMidSums).length = 128 ∧
    (cMidSums.filter fun s => cMidMiss s = 0).length = 162 ∧
    (cMidSums.filter fun s => s ∈ P200).length = 136 ∧
    [0, 59, 68, 127, 186, 245].map
        (fun m => (cMidSums.filter fun s => cMidMiss s = m).length)
      = [162, 181, 9, 94, 171, 86] := by
  decide +kernel

/-- Ordered distinct centre pairs. -/
def ordPairs : List (ℕ × ℕ) :=
  (List.range 19).flatMap fun i => (List.range 19).filterMap fun j =>
    if i ≠ j then some (i, j) else none

/-- Weighted sums `200 * (a * p_i + b * p_j)`; mean divides by `a+b`. -/
def wSums (a b : ℤ) : List ℤ :=
  ordPairs.map fun ij => a * pAt ij.1 + b * pAt ij.2

/-- Miss numerator `200(a+b) *` distance from weighted mean to
nearest centre. -/
def wMiss (a b : ℤ) (s : ℤ) : ℤ :=
  (P200.map fun p => |s - (a + b) * p|).foldl min 100000000

theorem weighted :
    ordPairs.length = 342 ∧
    (dedupFast (wSums 3 1)).length = 210 ∧
    ((wSums 3 1).filter fun s => wMiss 3 1 s = 0).length = 12 ∧
    (wSums 3 1).all (fun s => decide (wMiss 3 1 s = 0 ∨ 118 ≤ wMiss 3 1 s)) = true ∧
    (dedupFast (wSums 5 1)).length = 286 ∧
    ((wSums 5 1).filter fun s => wMiss 5 1 s = 0).length = 4 ∧
    (wSums 5 1).all (fun s => decide (wMiss 5 1 s = 0 ∨ 18 ≤ wMiss 5 1 s)) = true ∧
    (dedupFast (wSums 3 2)).length = 250 ∧
    ((wSums 3 2).filter fun s => wMiss 3 2 s = 0).length = 8 ∧
    (wSums 3 2).all (fun s => decide (wMiss 3 2 s = 0 ∨ 118 ≤ wMiss 3 2 s)) = true := by
  decide +kernel

/-- Midpoint-graph degrees: neighbours `j ≠ i` with `(v_i+v_j)/2`
in the value list (scaled: `v_i + v_j ∈ 2 • vals` for centres,
`c_i + c_j ∈ 2 • C100` for C). -/
def centreDeg (i : ℕ) : ℕ :=
  ((List.range 19).filter fun j =>
    j ≠ i ∧ decide (pAt i + pAt j ∈ P200.map (2 * ·))).length

def cDeg (i : ℕ) : ℕ :=
  ((List.range 38).filter fun j =>
    j ≠ i ∧ decide (cAt i + cAt j ∈ C100.map (2 * ·))).length

theorem midpoint_graphs :
    ((pairs 19).filter fun ij => decide (pAt ij.1 + pAt ij.2 ∈ P200.map (2 * ·))).length = 36 ∧
    (List.range 19).map centreDeg
      = [4, 3, 4, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 4, 4, 3, 4, 4, 4] ∧
    ((pairs 38).filter fun ij => decide (cAt ij.1 + cAt ij.2 ∈ C100.map (2 * ·))).length = 162 ∧
    (List.range 38).map cDeg
      = [9, 9, 8, 8, 9, 9, 8, 8, 9, 9, 8, 8, 9, 9, 8, 8, 9, 9, 8, 8,
         9, 9, 8, 8, 9, 9, 8, 8, 9, 9, 8, 8, 9, 9, 8, 8, 9, 9] := by
  decide +kernel

/-- Centre mean `4071/3800`, centred sum zero, and exact centred
antipodal pair sums (not zero, correcting the part text). -/
theorem mean_antipodal :
    P200.sum = 4071 ∧
    (List.range 9).map (fun i =>
      (pAt i : ℚ) / 200 + (pAt (18 - i) : ℚ) / 200 - 2 * (4071 / 3800))
      = [-177 / 475, 413 / 1900, -177 / 475, 413 / 1900, 413 / 1900,
         413 / 1900, 413 / 1900, -177 / 475, 413 / 1900] := by
  decide +kernel

end CollatzConjecture.BindingQuadKMeans
