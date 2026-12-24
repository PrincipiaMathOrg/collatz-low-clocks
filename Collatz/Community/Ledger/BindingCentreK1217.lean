import Mathlib

/- Binding centre k12-17 extinction/floor/variance/lattice SplitMu510.
Abstract finite algebra on the explicit scaled centre list pi = 200p.
Does NOT establish persistence or SplitMu Gamma instantiation. -/
namespace BindingCentreK1217

def pi : List ℤ := [-4823, -4215, -3725, -3117, -2509, -2019, -1411, -921, -313, 177, 785, 1275, 1883, 2491, 2981, 3589, 4079, 4687, 5177]

/-- Merge two sorted unique (size, sum, count) lists, adding counts. -/
def mergeC : ℕ → List (ℕ × ℤ × ℕ) → List (ℕ × ℤ × ℕ) → List (ℕ × ℤ × ℕ)
  | 0, xs, _ => xs
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then (x.1, x.2.1, x.2.2 + y.2.2) :: mergeC n xs ys
      else if x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.1 < y.2.1) then x :: mergeC n xs (y :: ys)
      else y :: mergeC n (x :: xs) ys

/-- All (subset size, subset sum, number of subsets) by DP over centres.
    Only a few hundred sums per size, so this is kernel-cheap. -/
def cstates : List (ℕ × ℤ × ℕ) :=
  pi.foldl (fun st x =>
    mergeC (2 * st.length + 2) st (st.map (fun q => (q.1 + 1, q.2.1 + x, q.2.2))))
    [(0, 0, 1)]

def atK (k : ℕ) : List (ℕ × ℤ × ℕ) := cstates.filter (fun q => q.1 = k)

/-- Distinct k-subset sums (= distinct k-subset means). -/
def distinctK (k : ℕ) : ℕ := (atK k).length

/-- k-subsets whose mean is a centre: S = (k : ℤ) * p for some centre p. -/
def hitK (k : ℕ) : ℕ :=
  (atK k).foldl (fun acc q =>
    if pi.any (fun p => q.2.1 = (k : ℤ) * p) then acc + q.2.2 else acc) 0

/-- Smallest nonzero |S - k p| over k-subset sums and centres p.
    Distance from mean to centre set is this / (200 k); 18/(200k) = 9/(100k). -/
def minMissNum (k : ℕ) : ℤ :=
  ((atK k).map (fun q => (pi.map (fun p => |q.2.1 - (k : ℤ) * p|)).foldl min 1000000000)
    |>.filter (fun d => d > 0)).foldl min 1000000000

/-- Sum over k-subsets of (19 S - k * total)^2, via counted sums. -/
def varNum (k : ℕ) : ℤ :=
  (atK k).foldl (fun acc q => acc + (q.2.2 : ℤ) * (19 * q.2.1 - (k : ℤ) * 4071) ^ 2) 0

theorem pi_basic : pi.length = 19 ∧ pi.sum = 4071 ∧
    (pi.map (fun x => x ^ 2)).sum = 177126211 := by decide +kernel

/-- mu = 4071/3800 and population variance 418603121/1805000, scaled form. -/
theorem mu_var : (4071 : ℚ) / (19 * 200) = 4071 / 3800 ∧
    (177126211 : ℚ) / (19 * 200 ^ 2) - (4071 / 3800) ^ 2 = 418603121 / 1805000 := by
  norm_num

theorem lattice : pi.all (fun x => x % 2 = 1) = true ∧
    (pi.map (fun x => x % 18)).dedup.length = 4 ∧
    pi.all (fun x => [1, 7, 11, 15].contains (x % 18)) = true ∧
    (List.zip pi pi.tail).all (fun p => p.2 - p.1 = 608 ∨ p.2 - p.1 = 490) = true := by
  decide +kernel

/-- 2 mu - p is never a centre: 2*4071 ≠ 19 (p + q) for centres p, q. -/
theorem two_mu_not_centre :
    pi.all (fun p => pi.all (fun q => !(2 * 4071 = 19 * (p + q)))) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem k12 : distinctK 12 = 289 ∧ hitK 12 = 46 ∧ minMissNum 12 = 18 ∧
    varNum 12 = 787456098275392 := by decide +kernel

/-- Variance of 12-subset means = popvar * (19-12)/(18*12), from varNum. -/
theorem var12 : (787456098275392 : ℚ) / (50388 * (3800 * 12) ^ 2)
    = (418603121 / 1805000) * (19 - 12) / (18 * 12) := by norm_num

set_option maxRecDepth 1000000 in
theorem k13 : distinctK 13 = 253 ∧ hitK 13 = 8 ∧ minMissNum 13 = 18 ∧
    varNum 13 = 393728049137696 := by decide +kernel

/-- Variance of 13-subset means = popvar * (19-13)/(18*13), from varNum. -/
theorem var13 : (393728049137696 : ℚ) / (27132 * (3800 * 13) ^ 2)
    = (418603121 / 1805000) * (19 - 13) / (18 * 13) := by norm_num

set_option maxRecDepth 1000000 in
theorem k14 : distinctK 14 = 209 ∧ hitK 14 = 0 ∧ minMissNum 14 = 18 ∧
    varNum 14 = 151433865052960 := by decide +kernel

/-- Variance of 14-subset means = popvar * (19-14)/(18*14), from varNum. -/
theorem var14 : (151433865052960 : ℚ) / (11628 * (3800 * 14) ^ 2)
    = (418603121 / 1805000) * (19 - 14) / (18 * 14) := by norm_num

set_option maxRecDepth 1000000 in
theorem k15 : distinctK 15 = 161 ∧ hitK 15 = 0 ∧ minMissNum 15 = 18 ∧
    varNum 15 = 43266818586560 := by decide +kernel

/-- Variance of 15-subset means = popvar * (19-15)/(18*15), from varNum. -/
theorem var15 : (43266818586560 : ℚ) / (3876 * (3800 * 15) ^ 2)
    = (418603121 / 1805000) * (19 - 15) / (18 * 15) := by norm_num

set_option maxRecDepth 1000000 in
theorem k16 : distinctK 16 = 106 ∧ hitK 16 = 0 ∧ minMissNum 16 = 18 ∧
    varNum 16 = 8653363717312 := by decide +kernel

/-- Variance of 16-subset means = popvar * (19-16)/(18*16), from varNum. -/
theorem var16 : (8653363717312 : ℚ) / (969 * (3800 * 16) ^ 2)
    = (418603121 / 1805000) * (19 - 16) / (18 * 16) := by norm_num

set_option maxRecDepth 1000000 in
theorem k17 : distinctK 17 = 56 ∧ hitK 17 = 0 ∧ minMissNum 17 = 18 ∧
    varNum 17 = 1081670464664 := by decide +kernel

/-- Variance of 17-subset means = popvar * (19-17)/(18*17), from varNum. -/
theorem var17 : (1081670464664 : ℚ) / (171 * (3800 * 17) ^ 2)
    = (418603121 / 1805000) * (19 - 17) / (18 * 17) := by norm_num

set_option maxRecDepth 1000000 in
/-- Complement hit asymmetry: hits for k = 2..7. -/
theorem hits_low : [2, 3, 4, 5, 6, 7].map hitK = [36, 112, 245, 429, 616, 737] := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- Complement distinct-count equality, k = 2..7 versus 17..12. -/
theorem distinct_complement :
    [2, 3, 4, 5, 6, 7].map distinctK = [17, 16, 15, 14, 13, 12].map distinctK := by
  decide +kernel

/-- Scaled miss 18 is distance 9/(100k) in centre units. -/
theorem min_dist_formula (k : ℕ) (hk : k ≠ 0) :
    (18 : ℚ) / (200 * k) = 9 / (100 * k) := by
  field_simp
  ring

end BindingCentreK1217
