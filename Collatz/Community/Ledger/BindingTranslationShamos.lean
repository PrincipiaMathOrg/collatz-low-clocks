import Mathlib

namespace CollatzConjecture.BindingTranslationShamos

/-!
Abstract exact finite algebra for the SplitMu510 binding dictionary.
`c100 p = 100 * c p = 2500 * A - 549 * s`.
Persistence/Gamma/coverage are NOT established.
Hoeffding D below uses the explicitly pinned strict-count ranks
`R = 1 + #{x_j < x_i}`, `S = 1 + #{y_j < y_i}`,
`Q = 1 + #{x_j < x_i and y_j < y_i}` in the standard formula.
Under that definition the values printed in the task do not hold; the
corrected values are proved and the discrepancy is stated explicitly.
-/

def binding : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]
def c100 (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1
def sortedC100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]
def g1 : List ℤ := [-2441, -2137, -1892, -1588, -1284, -1039, -735, -490, -186, 59, 363, 608, 912, 1216, 1461, 1765, 2010, 2314, 2559]
def g2 : List ℤ := [-2382, -2078, -1833, -1529, -1225, -980, -676, -431, -127, 118, 422, 667, 971, 1275, 1520, 1824, 2069, 2373, 2618]

theorem binding_characterization :
    ((List.range 18).flatMap fun i => (List.range (i + 9)).map fun A => (i + 8, A)).filter
        (fun p => decide (|c100 p| ≤ 2622)) = binding ∧ binding.length = 38 := by
  decide

theorem halves_translate :
    g2 = g1.map (fun x => x + 59) ∧ g1.length = 19 ∧ g2.length = 19 ∧
    (g1.sum : ℚ) / 1900 = 59 / 76 ∧ (g2.sum : ℚ) / 1900 = 649 / 475 ∧
    g1[9]? = some 59 ∧ g2[9]? = some 118 := by
  norm_num [g1, g2]

set_option maxRecDepth 65536 in
theorem mann_whitney :
    ((g1.product g2).filter (fun q => decide (q.2 < q.1))).length = 171 ∧
    ((g1.product g2).filter (fun q => decide (q.1 < q.2))).length = 190 ∧
    (171 : ℚ) / 361 = 9 / 19 ∧ (190 : ℚ) / 361 = 10 / 19 ∧
    ((171 : ℚ) - 190) / 361 = -1 / 19 ∧ ((190 : ℚ) - 171) / 361 = 1 / 19 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

def pairSums : List ℤ :=
  (sortedC100.product sortedC100).filterMap fun q =>
    if q.1 < q.2 then some (q.1 + q.2) else none

set_option maxRecDepth 65536 in
theorem shamos_pair_means :
    pairSums.length = 703 ∧ pairSums.sum = 150627 ∧
    (pairSums.filter (fun x => decide (x < -1284))).length = 175 ∧
    (pairSums.filter (fun x => decide (x ≤ -1284))).length = 176 ∧
    (pairSums.filter (fun x => decide (x < 236))).length = 349 ∧
    (pairSums.filter (fun x => decide (x ≤ 236))).length = 364 ∧
    (pairSums.filter (fun x => decide (x < 1697))).length = 525 ∧
    (pairSums.filter (fun x => decide (x ≤ 1697))).length = 528 ∧
    (150627 : ℚ) / (703 * 200) = 4071 / 3800 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by norm_num⟩

theorem hinges_gastwirth :
    sortedC100[9]? = some (-1225) ∧ sortedC100[28]? = some 1461 ∧
    ((-1225 : ℚ) / 100 + 1461 / 100) / 2 = 59 / 50 ∧
    ((-1225 : ℚ) / 100 + 2 * (177 / 200) + 1461 / 100) / 4 = 413 / 400 ∧
    sortedC100[11]? = some (-980) ∧ sortedC100[24]? = some 912 ∧
    (3 / 10 : ℚ) * (-980 / 100) + (2 / 5) * (177 / 200) + (3 / 10) * (912 / 100) = 3 / 20 ∧
    (((sortedC100.drop 9).take 20).sum : ℚ) / 2000 = 2183 / 2000 := by
  norm_num [sortedC100]

def sgn (x : ℤ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0
def xv (k : ℕ) (p : ℕ × ℕ) : ℤ :=
  if k = 0 then p.1 else if k = 1 then p.2 else 2 * p.2 - p.1

def rankX (k : ℕ) (p : ℕ × ℕ) : ℤ :=
  1 + (binding.filter (fun q => decide (xv k q < xv k p))).length
def rankY (p : ℕ × ℕ) : ℤ :=
  1 + (binding.filter (fun q => decide (c100 q < c100 p))).length
def rankQ (k : ℕ) (p : ℕ × ℕ) : ℤ :=
  1 + (binding.filter (fun q => decide (xv k q < xv k p ∧ c100 q < c100 p))).length

def hoeffdingNum (k : ℕ) : ℤ :=
  30 * ((36 * 35) * (binding.map (fun p => (rankQ k p - 1) * (rankQ k p - 2))).sum
    + (binding.map (fun p => (rankX k p - 1) * (rankX k p - 2) *
        (rankY p - 1) * (rankY p - 2))).sum
    - 2 * 36 * (binding.map (fun p => (rankX k p - 2) * (rankY p - 2) *
        (rankQ k p - 1))).sum)

set_option maxRecDepth 65536 in
theorem hoeffding_strict_corrected :
    (hoeffdingNum 0 : ℚ) / (38 * 37 * 36 * 35 * 34) = -5332 / 250971 ∧
    (hoeffdingNum 1 : ℚ) / (38 * 37 * 36 * 35 * 34) = 401 / 6783 ∧
    (hoeffdingNum 2 : ℚ) / (38 * 37 * 36 * 35 * 34) = 529 / 83657 ∧
    (-5332 : ℚ) / 250971 ≠ 426391 / 4302360 ∧
    (401 : ℚ) / 6783 ≠ 10669 / 98420 ∧
    (529 : ℚ) / 83657 ≠ 1759931 / 15058260 := by
  have h0 : hoeffdingNum 0 = -1279680 := by decide
  have h1 : hoeffdingNum 1 = 3560880 := by decide
  have h2 : hoeffdingNum 2 = 380880 := by decide
  norm_num [h0, h1, h2]

def pointPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (binding.product binding).filter (fun q => decide (q.1.1 < q.2.1 ∨ (q.1.1 = q.2.1 ∧ q.1.2 < q.2.2)))
def conc (k : ℕ) : ℕ :=
  (pointPairs.filter (fun q => decide
    (0 < (xv k q.2 - xv k q.1) * (c100 q.2 - c100 q.1)))).length
def disc (k : ℕ) : ℕ :=
  (pointPairs.filter (fun q => decide
    ((xv k q.2 - xv k q.1) * (c100 q.2 - c100 q.1) < 0))).length
def tieX (k : ℕ) : ℕ :=
  (pointPairs.filter (fun q => decide (xv k q.1 = xv k q.2))).length

set_option maxRecDepth 65536 in
theorem kendall_gamma_somers :
    conc 0 = 354 ∧ disc 0 = 327 ∧ tieX 0 = 22 ∧
    conc 1 = 410 ∧ disc 1 = 165 ∧ tieX 1 = 128 ∧
    conc 2 = 402 ∧ disc 2 = 256 ∧ tieX 2 = 45 ∧
    ((354 : ℚ) - 327) ^ 2 / ((354 + 327 + 22) * (354 + 327)) = 243 / 159581 ∧
    ((410 : ℚ) - 165) ^ 2 / ((410 + 165 + 128) * (410 + 165)) = 2401 / 16169 ∧
    ((402 : ℚ) - 256) ^ 2 / ((402 + 256 + 45) * (402 + 256)) = 10658 / 231287 ∧
    ((354 : ℚ) - 327) / (354 + 327) = 9 / 227 ∧
    ((410 : ℚ) - 165) / (410 + 165) = 49 / 115 ∧
    ((402 : ℚ) - 256) / (402 + 256) = 73 / 329 ∧
    ((354 : ℚ) - 327) / (354 + 327 + 22) = 27 / 703 ∧
    ((410 : ℚ) - 165) / (410 + 165 + 128) = 245 / 703 ∧
    ((402 : ℚ) - 256) / (402 + 256 + 45) = 146 / 703 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

def tauStarSum (k : ℕ) : ℤ :=
  (binding.map (fun p =>
    ((pointPairs.filter (fun q => decide (q.1 ≠ p ∧ q.2 ≠ p))).map
      (fun q => sgn ((xv k q.1 - xv k p) * (xv k q.2 - xv k p)) *
        sgn ((c100 q.1 - c100 p) * (c100 q.2 - c100 p)))).sum)).sum

set_option maxRecDepth 131072 in
set_option maxHeartbeats 1600000 in
theorem tau_star :
    tauStarSum 0 = 2426 ∧ tauStarSum 1 = 4633 ∧ tauStarSum 2 = 2962 ∧
    (2426 : ℚ) / 25308 = 1213 / 12654 ∧
    (4633 : ℚ) / 25308 = 4633 / 25308 ∧
    (2962 : ℚ) / 25308 = 1481 / 12654 := by
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

def signs : List ℤ := binding.map (fun p => sgn (c100 p))

set_option maxRecDepth 131072 in
set_option maxHeartbeats 1600000 in
theorem sign_tail_runs :
    (signs.filter (fun x => decide (0 < x))).length = 20 ∧
    (signs.filter (fun x => decide (x < 0))).length = 18 ∧
    (signs.filter (fun x => decide (x = 0))).length = 0 ∧
    ((List.range 19).map (fun i => Nat.choose 38 (i + 20))).sum = 119766321572 ∧
    (119766321572 : ℚ) / 274877906944 = 29941580393 / 68719476736 ∧
    ((signs.zip signs.tail).filter (fun q => decide (q.1 ≠ q.2))).length + 1 = 36 ∧
    (2 * 20 * 18 : ℚ) / 38 + 1 = 379 / 19 ∧
    (2 * 20 * 18 * (2 * 20 * 18 - 38) : ℚ) / (38 ^ 2 * 37) = 122760 / 13357 := by
  have hsigns : signs =
      [-1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1,
       -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1] := by
    decide
  refine ⟨by decide, by decide, by decide, by decide, by norm_num, ?_,
    by norm_num, by norm_num⟩
  rw [hsigns]; decide

end CollatzConjecture.BindingTranslationShamos
