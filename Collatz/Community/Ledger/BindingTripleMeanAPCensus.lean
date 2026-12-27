import Mathlib

namespace CollatzConjecture.BindingTripleMeanAPCensus

/-!
Abstract exact finite algebra for the SplitMu510 binding dictionary:
`c(s,A) = 25A - (549/100)s`, binding `|c| <= 1049/40`, 38 sorted C values,
19 centres `p_j`.  Computations are scaled to integers: `P200 = 200 * p_j`,
`C100 = 100 * C`.  Triple means use distinct indices `i < j < k`;
k-sums use distinct-index subsets; diffs use unordered pairs `i < j`.
Persistence/Gamma/coverage are NOT established; no Collatz identification.
All stated values were exact-verified in Python Fractions before drafting
and agree as stated.
-/

def P200 : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]
def C100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]
def centres : List ℚ := P200.map fun x => (x : ℚ) / 200

/-- Distinct-index triples of centre indices. -/
def triples : List (ℕ × ℕ × ℕ) :=
  (List.range 19).flatMap fun i => (List.range 19).flatMap fun j =>
    (List.range 19).filterMap fun k => if i < j ∧ j < k then some (i, j, k) else none

def pAt (i : ℕ) : ℤ := P200[i]?.getD 0
def cAt (i : ℕ) : ℤ := C100[i]?.getD 0

/-- Scaled triple sums `200 * (p_i + p_j + p_k)`. -/
def tripleSums : List ℤ := triples.map fun t => pAt t.1 + pAt t.2.1 + pAt t.2.2

/-- Miss numerator: `600 *` distance from triple mean to nearest centre. -/
def missNum (t : ℕ × ℕ × ℕ) : ℤ :=
  ((List.range 19).map fun j => |(pAt t.1 + pAt t.2.1 + pAt t.2.2) - 3 * pAt j|).foldl min 100000

theorem centres_length : centres.length = 19 ∧ C100.length = 38 := by decide +kernel

/-- (1) 969 triple means, 106 distinct, 112 hit a centre, miss distribution
(counts for miss `0, 59/300, 59/150, 127/300, 31/50, 49/60, 76/75,
121/100, 211/150`, i.e. numerators `0,118,236,254,372,490,608,726,844`
over 600); triple sums 106 distinct, max multiplicity 31. -/
theorem triple_means :
    triples.length = 969 ∧ tripleSums.dedup.length = 106 ∧
    (triples.filter fun t => missNum t = 0).length = 112 ∧
    [0, 118, 236, 254, 372, 490, 608, 726, 844].map
        (fun m => (triples.filter fun t => missNum t = m).length)
      = [112, 183, 32, 2, 98, 209, 213, 116, 4] ∧
    (tripleSums.dedup.map fun s => tripleSums.count s).foldl max 0 = 31 := by
  decide +kernel

/-- APs in the centre set, enumerated by their first two indices `(i, j)`,
`i < j`: `p_i + t * (p_j - p_i)` is a centre for all `t < k`. -/
def apStarts (k : ℕ) : List (ℕ × ℕ) :=
  ((List.range 19).flatMap fun i => (List.range 19).filterMap fun j =>
    if i < j then some (i, j) else none).filter fun ij =>
    (List.range k).all fun t => decide (pAt ij.1 + t * (pAt ij.2 - pAt ij.1) ∈ P200)

/-- (2) AP counts AP3..AP9 = 36,12,6,4,2,1,0; unique AP8 starts at indices
(4,6), i.e. indices 4,6,8,10,12,14,16,18; every AP5 has index step 2. -/
theorem ap_census :
    [3, 4, 5, 6, 7, 8, 9].map (fun k => (apStarts k).length) = [36, 12, 6, 4, 2, 1, 0] ∧
    apStarts 8 = [(4, 6)] ∧
    (apStarts 5).all (fun ij => ij.2 = ij.1 + 2) = true := by
  decide +kernel

/-- Thirds `(2 p_i + p_j) / 3`, `i ≠ j`; miss numerator over 600. -/
def thirdPairs : List (ℕ × ℕ) :=
  (List.range 19).flatMap fun i => (List.range 19).filterMap fun j =>
    if i ≠ j then some (i, j) else none
def thirdMissNum (ij : ℕ × ℕ) : ℤ :=
  ((List.range 19).map fun j => |(2 * pAt ij.1 + pAt ij.2) - 3 * pAt j|).foldl min 100000

/-- (3) 342 thirds, 24 hit a centre, miss distribution with the same
support as triple means. -/
theorem thirds :
    thirdPairs.length = 342 ∧
    (thirdPairs.filter fun ij => thirdMissNum ij = 0).length = 24 ∧
    [0, 118, 236, 254, 372, 490, 608, 726, 844].map
        (fun m => (thirdPairs.filter fun ij => thirdMissNum ij = m).length)
      = [24, 58, 20, 3, 39, 74, 75, 43, 6] := by
  decide +kernel

/-- Unordered-pair absolute diffs, scaled: centres by 200, C by 100. -/
def centreDiffs : List ℤ :=
  ((List.range 19).flatMap fun i => (List.range 19).filterMap fun j =>
    if i < j then some (i, j) else none).map fun ij => |pAt ij.2 - pAt ij.1|
def cDiffs : List ℤ :=
  ((List.range 38).flatMap fun i => (List.range 38).filterMap fun j =>
    if i < j then some (i, j) else none).map fun ij => |cAt ij.2 - cAt ij.1|

/-- (4) Centre diff support has 33 values, C diff support 70; centre
support (scaled to C units, i.e. halved) is a strict subset of C support;
37 C-only diffs, smallest `59/100`; modal diff `549/100` occurs 15 times
among centre pairs and 32 times among C pairs. -/
theorem diff_supports :
    centreDiffs.dedup.length = 33 ∧ cDiffs.dedup.length = 70 ∧
    (centreDiffs.dedup.all fun d => decide (d / 2 ∈ cDiffs ∧ d % 2 = 0)) = true ∧
    (cDiffs.dedup.filter fun d => decide (2 * d ∉ centreDiffs)).length = 37 ∧
    (cDiffs.dedup.filter fun d => decide (2 * d ∉ centreDiffs)).foldl min 100000 = 59 ∧
    centreDiffs.count 1098 = 15 ∧ cDiffs.count 549 = 32 := by
  decide +kernel

/-- Distinct-index k-sums of centres, scaled by 200. -/
def kSums (k : ℕ) : List ℤ := (P200.sublistsLen k).map List.sum

/- (5) k-sum distinct counts / max multiplicities for k = 2..6:
56/8, 106/31, 161/101, 209/272, 253/571.  Ordered-pair sums/diffs:
`|p+p| = 64`, `|p-p| = 67`, both energies 3071.
Distinct counts and multiplicities are computed from the runs of a
fuel-based mergesort of the k-sum list (dedup/count kernel-timed out). -/
def mergeF : ℕ → List ℤ → List ℤ → List ℤ
  | 0, xs, _ => xs
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeF n xs (y :: ys) else y :: mergeF n (x :: xs) ys

def sortF : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | n + 1, xs =>
      mergeF xs.length (sortF n (xs.take (xs.length / 2)))
        (sortF n (xs.drop (xs.length / 2)))

def runs : List ℤ → List (ℤ × ℕ)
  | [] => []
  | x :: xs =>
      match runs xs with
      | [] => [(x, 1)]
      | (y, c) :: rest => if x = y then (y, c + 1) :: rest else (x, 1) :: (y, c) :: rest

def kRuns (k : ℕ) : List (ℤ × ℕ) := runs (sortF (kSums k).length (kSums k))

set_option maxRecDepth 1000000 in
theorem k_sums :
    [2, 3, 4, 5, 6].map (fun k => (kRuns k).length) = [56, 106, 161, 209, 253] ∧
    [2, 3, 4, 5, 6].map (fun k => ((kRuns k).map Prod.snd).foldl max 0)
      = [8, 31, 101, 272, 571] := by
  decide +kernel

def pairSums : List ℤ :=
  (List.range 19).flatMap fun i => (List.range 19).map fun j => pAt i + pAt j
def pairDiffs : List ℤ :=
  (List.range 19).flatMap fun i => (List.range 19).map fun j => pAt i - pAt j

theorem pair_energies :
    pairSums.dedup.length = 64 ∧ pairDiffs.dedup.length = 67 ∧
    (pairSums.dedup.map fun s => (pairSums.count s) ^ 2).sum = 3071 ∧
    (pairDiffs.dedup.map fun s => (pairDiffs.count s) ^ 2).sum = 3071 := by
  decide +kernel

end CollatzConjecture.BindingTripleMeanAPCensus
