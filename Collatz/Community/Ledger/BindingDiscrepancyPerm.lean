import Mathlib.Tactic

namespace CollatzConjecture.BindingDiscrepancyPerm

/-- SplitMu510 binding dictionary, integer-scaled: `cs = 100*c` for
`c(s,A) = 25A - (549/100)s`, `s = 8..25`, `A = 0..s`, binding
`|c| ≤ 1049/40`, sorted (38 values); `ps = 200*p` for the 19 pair
centres `p_j = (C[2j] + C[2j+1]) / 2`. Abstract exact-rational finite
algebra only: discrepancy permutation, pair-difference CDF, midpoint
nearest-centre distances, slope/covering envelope, gap-word
transitions. Persistence, Gamma and coverage (`lean-647421c29819`)
are caller hypotheses, not established here; no Collatz
identification is claimed. -/
def cs : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588,
  -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127,
  59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765,
  1824, 2010, 2069, 2314, 2373, 2559, 2618]

/-- Pair centres scaled by 200. -/
def ps : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411,
  -921, -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

/-- Discrepancy permutation. -/
def perm : List ℤ := [0, 4, -1, 3, 7, 2, 6, 1, 5]

/-- Dictionary shape: 38 values, 19 centres, every pair width
`59/100`, centre gaps `L = 76/25` (608 scaled) ten times and
`S = 49/20` (490 scaled) eight times in the word
`LSLLSLSLSLSLLSLSLS`, and `C` gaps `59/100` x19, `49/20` x10,
`93/50` x8 (scaled by 100: 59, 245, 186). -/
theorem dictionary :
    cs.length = 38 ∧ ps.length = 19 ∧
    (List.range 19).map (fun j => cs[2 * j]! + cs[2 * j + 1]!) = ps ∧
    (List.range 19).map (fun j => cs[2 * j + 1]! - cs[2 * j]!) =
      List.replicate 19 59 ∧
    (List.zipWith (· - ·) ps.tail ps) =
      [608, 490, 608, 608, 490, 608, 490, 608, 490, 608, 490, 608,
       608, 490, 608, 490, 608, 490] ∧
    ((List.zipWith (· - ·) cs.tail cs).filter (· = 59)).length = 19 ∧
    ((List.zipWith (· - ·) cs.tail cs).filter (· = 245)).length = 10 ∧
    ((List.zipWith (· - ·) cs.tail cs).filter (· = 186)).length = 8 := by
  decide +kernel

/-- Discrepancy permutation: `p_j - (p_0 + 25j/9) = (59/900) *
perm[j mod 9]`, scaled by 1800 as
`9 * (ps[j] - ps[0]) - 5000 * j = 118 * perm[j % 9]`. -/
theorem discrepancy :
    (List.range 19).map
        (fun j : ℕ => 9 * (ps[j]! - ps[0]!) - 5000 * (j : ℤ)) =
      (List.range 19).map (fun j : ℕ => 118 * perm[j % 9]!) := by
  decide +kernel

/-- Lag-`h` second differences of the centres lie in
`{-59/100, 0, 59/100}` (scaled by 200: `-118, 0, 118`) for every
`h = 1..9`, with exact counts `(neg, zero, pos)`:
h=1 (8,2,7), h=2 (2,11,2), h=3 (5,5,3), h=4 (3,6,2), h=5 (2,5,2),
h=6 (2,2,3), h=7 (0,4,1), h=8 (2,0,1), h=9 (0,1,0). -/
theorem lag_second_diffs :
    ∀ h ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9],
      let d := (List.range (19 - 2 * h)).map
        (fun j => ps[j + 2 * h]! - 2 * ps[j + h]! + ps[j]!)
      (d.filter (· = -118)).length =
          [8, 2, 5, 3, 2, 2, 0, 2, 0][h - 1]! ∧
      (d.filter (· = 0)).length =
          [2, 11, 5, 6, 5, 2, 4, 0, 1][h - 1]! ∧
      (d.filter (· = 118)).length =
          [7, 2, 3, 2, 2, 3, 1, 1, 0][h - 1]! ∧
      d.length = 19 - 2 * h := by
  decide +kernel

/-- Centre pair differences (171 of them, scaled by 200): CDF
`≤ 3 : 8`, `≤ 549/100 : 33`, `≤ 10 : 51`, `≤ 25 : 126`,
`≤ 30 : 135`; median `1647/100` (scaled 3294); mean
`158471/8550` (scaled sum 633884 over 171). -/
def pairDiffs : List ℤ :=
  (List.range 19).flatMap (fun i =>
    (List.range (19 - i - 1)).map (fun k => ps[i + 1 + k]! - ps[i]!))

theorem pair_diff_cdf :
    pairDiffs.length = 171 ∧
    (pairDiffs.filter (· ≤ 600)).length = 8 ∧
    (pairDiffs.filter (· ≤ 1098)).length = 33 ∧
    (pairDiffs.filter (· ≤ 2000)).length = 51 ∧
    (pairDiffs.filter (· ≤ 5000)).length = 126 ∧
    (pairDiffs.filter (· ≤ 6000)).length = 135 ∧
    pairDiffs.sum = 633884 ∧
    (633884 : ℚ) / (200 * 171) = 158471 / 8550 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by norm_num⟩

/-- Midpoint nearest-centre distances: for the 171 centre-pair
midpoints, the distance to the nearest centre is `0` x36,
`59/200` x45, `93/100` x9, `49/40` x45, `38/25` x36. Scaled by
400 these are `0, 118, 372, 490, 608`, computed as
`min_k |ps[i] + ps[j] - 2 * ps[k]|`. -/
def midpointDist : List ℤ :=
  (List.range 19).flatMap (fun i =>
    (List.range (19 - i - 1)).map (fun k =>
      ((List.range 19).map (fun m =>
        |ps[i]! + ps[i + 1 + k]! - 2 * ps[m]!|)).foldl min 100000))

theorem midpoint_nearest :
    midpointDist.length = 171 ∧
    (midpointDist.filter (· = 0)).length = 36 ∧
    (midpointDist.filter (· = 118)).length = 45 ∧
    (midpointDist.filter (· = 372)).length = 9 ∧
    (midpointDist.filter (· = 490)).length = 45 ∧
    (midpointDist.filter (· = 608)).length = 36 := by
  decide +kernel

/-- Slopes `(p_j - p_i) / (j - i)` all lie in `[49/20, 76/25]`
(scaled: `490 * (j-i) ≤ ps[j] - ps[i] ≤ 608 * (j-i)`), equal `S`
8 times, `L` 12 times, and the modal slope `549/200` 47 times.
Nearest-neighbour distances: centres `49/20` x16 and `76/25` x3
(scaled 490/608); every `C` value has nearest neighbour `59/100`
(scaled by 100: 59). -/
def slopePairs : List (ℤ × ℤ) :=
  (List.range 19).flatMap (fun i =>
    (List.range (19 - i - 1)).map (fun k =>
      (ps[i + 1 + k]! - ps[i]!, (k + 1 : ℤ))))

theorem slopes :
    slopePairs.length = 171 ∧
    (slopePairs.filter (fun q => 490 * q.2 ≤ q.1 ∧ q.1 ≤ 608 * q.2)).length
      = 171 ∧
    (slopePairs.filter (fun q => q.1 = 490 * q.2)).length = 8 ∧
    (slopePairs.filter (fun q => q.1 = 608 * q.2)).length = 12 ∧
    (slopePairs.filter (fun q => q.1 = 549 * q.2)).length = 47 := by
  decide +kernel

def nnCentre : List ℤ :=
  (List.range 19).map (fun j =>
    ((List.range 19).filter (· ≠ j)).map
      (fun i => ((ps[j]! - ps[i]!).natAbs : ℤ)) |>.foldl min 100000)

def nnC : List ℤ :=
  (List.range 38).map (fun j =>
    ((List.range 38).filter (· ≠ j)).map
      (fun i => ((cs[j]! - cs[i]!).natAbs : ℤ)) |>.foldl min 100000)

theorem nearest_neighbours :
    (nnCentre.filter (· = 490)).length = 16 ∧
    (nnCentre.filter (· = 608)).length = 3 ∧
    nnC = List.replicate 38 59 := by
  decide +kernel

/-- Minimum interval covers of the centres by intervals of radius
`r` (diameter `2r`, scaled by 200: `400r`): `r = 1 : 19`,
`5/4 : 11`, `3/2 : 11`, `2 : 10`, `5/2 : 10`, `3 : 7`. Each count
is certified both ways below: an explicit grouping of the centres
into that many groups of diameter at most `400r` (upper bound), and
that many centres pairwise more than `400r` apart (lower bound, so
no interval of radius `r` contains two of them). -/
def coverGroups : List (List (List ℕ)) :=
  [[ [0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11],
     [12], [13], [14], [15], [16], [17], [18] ],
   [ [0], [1, 2], [3], [4, 5], [6, 7], [8, 9], [10, 11], [12],
     [13, 14], [15, 16], [17, 18] ],
   [ [0], [1, 2], [3], [4, 5], [6, 7], [8, 9], [10, 11], [12],
     [13, 14], [15, 16], [17, 18] ],
   [ [0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13],
     [14, 15], [16, 17], [18] ],
   [ [0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13],
     [14, 15], [16, 17], [18] ],
   [ [0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14],
     [15, 16, 17], [18] ]]

def coverWitness : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
   [0, 1, 3, 4, 6, 8, 10, 12, 13, 15, 17],
   [0, 1, 3, 4, 6, 8, 10, 12, 13, 15, 17],
   [0, 2, 4, 6, 8, 10, 12, 14, 16, 18],
   [0, 2, 4, 6, 8, 10, 12, 14, 16, 18],
   [0, 3, 6, 9, 12, 15, 18]]

/-- Scaled diameters `400r` for `r = 1, 5/4, 3/2, 2, 5/2, 3`. -/
def coverDiam : List ℤ := [400, 500, 600, 800, 1000, 1200]

theorem interval_covers :
    ∀ t ∈ [0, 1, 2, 3, 4, 5],
      coverGroups[t]!.length = [19, 11, 11, 10, 10, 7][t]! ∧
      coverWitness[t]!.length = [19, 11, 11, 10, 10, 7][t]! ∧
      coverGroups[t]!.flatten = List.range 19 ∧
      (coverGroups[t]!.all (fun g =>
        ps[g.getLast!]! - ps[g.head!]! ≤ coverDiam[t]!)) = true ∧
      ((List.zipWith (· - ·) (coverWitness[t]!.tail.map (fun j => ps[j]!))
          (coverWitness[t]!.map (fun j => ps[j]!))).all
        (· > coverDiam[t]!)) = true := by
  decide +kernel

/-- Gap-word transitions for `LSLLSLSLSLSLLSLSLS` (L = 608,
S = 490 scaled): `LS` x8, `SL` x7, `LL` x2, `SS` x0 — no two
short gaps are adjacent. Distinct subwords of length `k` number
`min (k+1) 9` for `k = 1..9`. -/
def gapWord : List ℤ := List.zipWith (· - ·) ps.tail ps

theorem transitions :
    ((List.zip gapWord gapWord.tail).filter
      (fun q => q = (608, 490))).length = 8 ∧
    ((List.zip gapWord gapWord.tail).filter
      (fun q => q = (490, 608))).length = 7 ∧
    ((List.zip gapWord gapWord.tail).filter
      (fun q => q = (608, 608))).length = 2 ∧
    ((List.zip gapWord gapWord.tail).filter
      (fun q => q = (490, 490))).length = 0 := by
  decide +kernel

theorem subwords :
    ∀ k ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9],
      ((List.range (19 - k)).map
        (fun i => (gapWord.drop i).take k)).eraseDups.length =
        min (k + 1) 9 := by
  decide +kernel

end CollatzConjecture.BindingDiscrepancyPerm
