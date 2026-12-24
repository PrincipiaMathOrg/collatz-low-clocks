import Mathlib.Tactic

namespace CollatzConjecture.BindingKMeansFloors

/-- SplitMu510 binding dictionary, integer-scaled: `cs = 100*c`
(38 values), `ps = 200*p` for the 19 pair centres. Abstract finite
dictionary algebra only: `k`-subset-mean separation floors,
complement symmetry, midpoint-graph clique partition, weighted
means and leave-one-out means. Coverage, Gamma, persistence and any
orbit identification are caller hypotheses, not established here. -/
def cs : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588,
  -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127,
  59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765,
  1824, 2010, 2069, 2314, 2373, 2559, 2618]

def ps : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411,
  -921, -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

/-- Merge two association lists of `(k, subset sum, count)` sorted
by `(k, sum)`, adding counts on equal keys. -/
def merge : List (ℕ × ℤ × ℕ) → List (ℕ × ℤ × ℕ) → List (ℕ × ℤ × ℕ)
  | [], ys => ys
  | xs, [] => xs
  | (k₁, s₁, c₁) :: xs, (k₂, s₂, c₂) :: ys =>
      if k₁ < k₂ ∨ (k₁ = k₂ ∧ s₁ < s₂) then
        (k₁, s₁, c₁) :: merge xs ((k₂, s₂, c₂) :: ys)
      else if k₂ < k₁ ∨ (k₂ = k₁ ∧ s₂ < s₁) then
        (k₂, s₂, c₂) :: merge ((k₁, s₁, c₁) :: xs) ys
      else
        (k₁, s₁, c₁ + c₂) :: merge xs ys
termination_by xs ys => xs.length + ys.length

/-- Subset-sum counting DP: `dpOf vals kmax` lists every
`(k, sum, count)` with `k ≤ kmax`, where `count` is the number of
`k`-subsets of `vals` with that sum. -/
def dpOf (vals : List ℤ) (kmax : ℕ) : List (ℕ × ℤ × ℕ) :=
  vals.foldl (fun dp x =>
    merge dp ((dp.filter (fun e => e.1 < kmax)).map
      (fun e => (e.1 + 1, e.2.1 + x, e.2.2)))) [(0, 0, 1)]

def entries (dp : List (ℕ × ℤ × ℕ)) (k : ℕ) : List (ℕ × ℤ × ℕ) :=
  dp.filter (fun e => e.1 = k)

/-- Scaled miss of a `k`-subset sum `s`: `min_v |s - k*v|`. For `cs`
the true miss is this divided by `100k`; for `ps` by `200k`. -/
def missOf (vals : List ℤ) (k : ℕ) (s : ℤ) : ℕ :=
  (vals.map (fun v => (s - (k : ℤ) * v).natAbs)).foldl min 100000000

/-- `C` `k`-means for `k = 3, 4, 5`: totals `8436, 73815, 501942`,
distinct means `263, 427, 610`, hits `947, 4637, 20074`, miss
supports `13, 21, 31`, and the nonhit floor is exactly `9/(100k)`
(scaled miss `9`, attained `107, 2906, 25949` times, no scaled miss
in `1..8`). -/
theorem c_kmeans :
    ∀ k ∈ [3, 4, 5],
      let e := entries (dpOf cs 5) k
      e.length = [263, 427, 610][k - 3]! ∧
      (e.map (fun x => x.2.2)).sum = [8436, 73815, 501942][k - 3]! ∧
      ((e.filter (fun x => missOf cs k x.2.1 = 0)).map
        (fun x => x.2.2)).sum = [947, 4637, 20074][k - 3]! ∧
      (e.map (fun x => missOf cs k x.2.1)).eraseDups.length =
        [13, 21, 31][k - 3]! ∧
      ((e.filter (fun x => missOf cs k x.2.1 = 9)).map
        (fun x => x.2.2)).sum = [107, 2906, 25949][k - 3]! ∧
      (e.filter (fun x => 0 < missOf cs k x.2.1 ∧
        missOf cs k x.2.1 < 9)).length = 0 := by
  decide +kernel

/-- Centre `k`-means for `k = 8..11`: totals `75582, 92378, 92378,
75582`, distinct `312, 328, 328, 312`, hits `712, 547, 327, 149`,
supports `49, 56, 66, 76`, nonhit floor exactly `9/(100k)` (scaled
miss `18`, attained `203, 546, 802, 779` times, none in `1..17`). -/
theorem centre_kmeans :
    ∀ k ∈ [8, 9, 10, 11],
      let e := entries (dpOf ps 11) k
      e.length = [312, 328, 328, 312][k - 8]! ∧
      (e.map (fun x => x.2.2)).sum =
        [75582, 92378, 92378, 75582][k - 8]! ∧
      ((e.filter (fun x => missOf ps k x.2.1 = 0)).map
        (fun x => x.2.2)).sum = [712, 547, 327, 149][k - 8]! ∧
      (e.map (fun x => missOf ps k x.2.1)).eraseDups.length =
        [49, 56, 66, 76][k - 8]! ∧
      ((e.filter (fun x => missOf ps k x.2.1 = 18)).map
        (fun x => x.2.2)).sum = [203, 546, 802, 779][k - 8]! ∧
      (e.filter (fun x => 0 < missOf ps k x.2.1 ∧
        missOf ps k x.2.1 < 18)).length = 0 := by
  decide +kernel

/-- Complement symmetry: centre total `4071` (mean `4071/3800`), and
for every `k = 2..9` the `(19-k)`-subset sums with counts are the
image of the `k`-subset sums under `s ↦ 4071 - s` (exact multiset
identity, listed in reverse order). -/
theorem complement_symmetry :
    ps.sum = 4071 ∧
    ∀ k ∈ [2, 3, 4, 5, 6, 7, 8, 9],
      (entries (dpOf ps 19) (19 - k)).map (fun x => (x.2.1, x.2.2)) =
        ((entries (dpOf ps 19) k).map
          (fun x => (4071 - x.2.1, x.2.2))).reverse := by
  decide +kernel

/-- Midpoint graph edge: midpoint of the two values is again in the
set. -/
def edge (vals : List ℤ) (i j : ℕ) : Bool :=
  i ≠ j ∧ (vals[i]! + vals[j]!) % 2 = 0 ∧ (vals[i]! + vals[j]!) / 2 ∈ vals

/-- Centre midpoint components `K5+K4+K5+K5` by index. -/
def centreComp : List ℕ :=
  [0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 3, 0, 1, 2, 3, 0]

/-- `C` midpoint components `2K10+2K9` by index. -/
def cComp : List ℕ :=
  [0, 1, 2, 3, 1, 0, 3, 2, 1, 0, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3,
   0, 1, 3, 2, 1, 0, 3, 2, 0, 1, 2, 3, 1, 0, 3, 2, 0, 1]

/-- The midpoint graphs are exactly the disjoint clique unions on
the stated components: edge iff distinct indices in one component.
Hence midpoint-closure is transitive on each set, with 4 classes. -/
theorem midpoint_cliques :
    (∀ i ∈ List.range 19, ∀ j ∈ List.range 19,
      edge ps i j = (i ≠ j ∧ centreComp[i]! = centreComp[j]!)) ∧
    (∀ i ∈ List.range 38, ∀ j ∈ List.range 38,
      edge cs i j = (i ≠ j ∧ cComp[i]! = cComp[j]!)) := by
  decide +kernel

def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap (fun i =>
    (List.range (n - i - 1)).map (fun k => (i, i + 1 + k)))

def triangles (vals : List ℤ) (n : ℕ) : ℕ :=
  let triples := (List.range n).flatMap (fun i =>
    (List.range (n - i - 1)).flatMap (fun a =>
      (List.range (n - i - a - 2)).map (fun b =>
        (i, i + 1 + a, i + 2 + a + b))))
  (triples.filter (fun t => edge vals t.1 t.2.1 ∧ edge vals t.1 t.2.2 ∧
    edge vals t.2.1 t.2.2)).length

def commonNeighbours (vals : List ℤ) (n i j : ℕ) : ℕ :=
  ((List.range n).filter (fun m =>
    edge vals i m ∧ edge vals j m)).length

/-- Midpoint graph counts: centres 36 edges, 34 triangles, common
neighbours 2 on 6 edges and 3 on 30 edges, 0 on all 135 nonedges;
`C` 162 edges, 408 triangles, common neighbours 7 on 72 edges and
8 on 90 edges, 0 on all 541 nonedges. -/
theorem midpoint_counts :
    ((pairs 19).filter (fun q => edge ps q.1 q.2)).length = 36 ∧
    triangles ps 19 = 34 ∧
    ((pairs 19).filter (fun q => edge ps q.1 q.2 ∧
      commonNeighbours ps 19 q.1 q.2 = 2)).length = 6 ∧
    ((pairs 19).filter (fun q => edge ps q.1 q.2 ∧
      commonNeighbours ps 19 q.1 q.2 = 3)).length = 30 ∧
    ((pairs 19).filter (fun q => ¬edge ps q.1 q.2 ∧
      commonNeighbours ps 19 q.1 q.2 = 0)).length = 135 ∧
    ((pairs 38).filter (fun q => edge cs q.1 q.2)).length = 162 ∧
    triangles cs 38 = 408 ∧
    ((pairs 38).filter (fun q => edge cs q.1 q.2 ∧
      commonNeighbours cs 38 q.1 q.2 = 7)).length = 72 ∧
    ((pairs 38).filter (fun q => edge cs q.1 q.2 ∧
      commonNeighbours cs 38 q.1 q.2 = 8)).length = 90 ∧
    ((pairs 38).filter (fun q => ¬edge cs q.1 q.2 ∧
      commonNeighbours cs 38 q.1 q.2 = 0)).length = 541 := by
  decide +kernel

/-- `C` ordered weighted means: `2:1` has 290 distinct values, 126
hits, miss support 13, nonhit floor `3/100 = 9/300`; `3:1` has 497
distinct, 58 hits, support 22, floor `9/400` (scaled miss 9 in both
cases, none in `1..8`). -/
def weighted (a b : ℤ) : List ℤ :=
  (List.range 38).flatMap (fun i =>
    ((List.range 38).filter (fun j => j ≠ i)).map
      (fun j => a * cs[i]! + b * cs[j]!))

theorem weighted_means :
    (weighted 2 1).length = 1406 ∧ (weighted 2 1).eraseDups.length = 290 ∧
    ((weighted 2 1).filter (fun v => missOf cs 3 v = 0)).length = 126 ∧
    ((weighted 2 1).map (fun v => missOf cs 3 v)).eraseDups.length = 13 ∧
    ((weighted 2 1).filter (fun v => missOf cs 3 v = 9)).length > 0 ∧
    ((weighted 2 1).filter (fun v => 0 < missOf cs 3 v ∧
      missOf cs 3 v < 9)).length = 0 ∧
    (weighted 3 1).length = 1406 ∧ (weighted 3 1).eraseDups.length = 497 ∧
    ((weighted 3 1).filter (fun v => missOf cs 4 v = 0)).length = 58 ∧
    ((weighted 3 1).map (fun v => missOf cs 4 v)).eraseDups.length = 22 ∧
    ((weighted 3 1).filter (fun v => missOf cs 4 v = 9)).length > 0 ∧
    ((weighted 3 1).filter (fun v => 0 < missOf cs 4 v ∧
      missOf cs 4 v < 9)).length = 0 := by
  decide +kernel

/-- Leave-one-out centre 18-means: 19 distinct, none hits a centre,
smallest miss `1/36` (scaled miss `100`, since the true miss is the
scaled miss over `200*18 = 3600`), all misses distinct, largest
`1309/900` (scaled `5236`). -/
theorem loo_means :
    let sums := (List.range 19).map (fun i => ps.sum - ps[i]!)
    sums.eraseDups.length = 19 ∧
    (sums.filter (fun s => missOf ps 18 s = 0)).length = 0 ∧
    (sums.map (fun s => missOf ps 18 s)).eraseDups.length = 19 ∧
    (sums.map (fun s => missOf ps 18 s)).foldl min 100000000 = 100 ∧
    (sums.map (fun s => missOf ps 18 s)).foldl max 0 = 5236 := by
  decide +kernel

end CollatzConjecture.BindingKMeansFloors
