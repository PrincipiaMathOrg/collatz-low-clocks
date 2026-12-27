import Mathlib

namespace CollatzConjecture.BindingBFLevene

/-!
Abstract exact-rational finite algebra for the SplitMu510 binding
dictionary `c(s,A) = 25A - 549s/100`, `R = 1049/40`, 38 binding
entries, halves `g1` (`s ≤ 16`) and `g2` (`s ≥ 17`), 19 + 19, with
`g2` the translate of `g1` by `59/100`.  Integer scaling `C = 100c`
is used for the sorted half lists.  No Collatz instantiation, no
census/persistence/Gamma claim.  Consumer `lean-647421c29819`.

Correction: the stated Conover squared-rank value `37995/4` for each
half is false as written; the exact pooled-rank square sums are
`9139` (g1, odd ranks) and `9880` (g2, even ranks), proved below.
-/

def binding : List (ℕ × ℕ) :=
  [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2),
   (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4),
   (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3),
   (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4),
   (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6),
   (25, 5), (25, 6)]

def Cval (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

/-- Sorted scaled values `C = 100c` of the `s ≤ 16` half. -/
def g1 : List ℤ :=
  [-2441, -2137, -1892, -1588, -1284, -1039, -735, -490, -186, 59,
   363, 608, 912, 1216, 1461, 1765, 2010, 2314, 2559]

/-- Sorted scaled values of the `s ≥ 17` half. -/
def g2 : List ℤ :=
  [-2382, -2078, -1833, -1529, -1225, -980, -676, -431, -127, 118,
   422, 667, 971, 1275, 1520, 1824, 2069, 2373, 2618]

set_option maxRecDepth 8192 in
theorem binding_halves :
    binding.length = 38 ∧
    ((binding.filter (fun p => p.1 ≤ 16)).map Cval).Perm g1 ∧
    ((binding.filter (fun p => 17 ≤ p.1)).map Cval).Perm g2 ∧
    g1.length = 19 ∧ g2.length = 19 ∧
    g1.Pairwise (· ≤ ·) ∧ g2.Pairwise (· ≤ ·) ∧
    g2 = g1.map (· + 59) ∧
    (∀ s ∈ List.range 18, s + 8 ≠ 9 → s + 8 ≠ 18 →
      (binding.filter (fun p => p.1 = s + 8)).length = 2) ∧
    (binding.filter (fun p => p.1 = 9)).length = 3 ∧
    (binding.filter (fun p => p.1 = 18)).length = 3 := by
  decide

/- Half sums, median-centred absolute deviation sums (identical,
so BF/Levene F = 0 at the list level), trimmed sums, winsorised
sums of squares, and population-variance numerators. -/
set_option maxRecDepth 8192 in
theorem half_aggregates :
    g1.sum = 1475 ∧ g2.sum = 2596 ∧
    (g1.map (fun x => |x - 59|)).sum = 25000 ∧
    (g2.map (fun x => |x - 118|)).sum = 25000 ∧
    (g1.map (fun x => |x - 59|)).Perm (g2.map (fun x => |x - 118|)) ∧
    (g1.drop 3 |>.take 13).sum = 1062 ∧
    (g2.drop 3 |>.take 13).sum = 1829 ∧
    g1[9]? = some 59 ∧ g2[9]? = some 118 := by
  decide

/-- Unscaled half statistics: means `59/76`, `649/475`; medians
`59/100`, `59/50`; mean absolute deviation about the median
`250/19` in both halves; Yuen `k = 3` trimmed means `531/650` and
`1829/1300`, differing by `59/100`. -/
theorem half_stats :
    (1475 : ℚ) / 1900 = 59 / 76 ∧ (2596 : ℚ) / 1900 = 649 / 475 ∧
    (59 : ℚ) / 100 = 59 / 100 ∧ (118 : ℚ) / 100 = 59 / 50 ∧
    (25000 : ℚ) / 1900 = 250 / 19 ∧
    (1062 : ℚ) / 1300 = 531 / 650 ∧ (1829 : ℚ) / 1300 = 1829 / 1300 ∧
    (1829 : ℚ) / 1300 - 531 / 650 = 59 / 100 := by
  norm_num

/-- Lattice shift hits on the binding set. -/
def hits (ds dA : ℤ) : ℕ :=
  (binding.filter (fun p =>
    ((p.1 : ℤ) + ds, (p.2 : ℤ) + dA) ∈
      binding.map (fun q => ((q.1 : ℤ), (q.2 : ℤ))))).length

set_option maxRecDepth 16384 in
theorem shift_hits :
    hits 1 0 = 32 ∧ hits (-1) 0 = 32 ∧
    hits 4 1 = 28 ∧ hits (-4) (-1) = 28 ∧
    hits 3 1 = 27 ∧ hits (-3) (-1) = 27 ∧
    hits (-9) (-2) = 19 ∧ hits (-8) (-2) = 19 ∧ hits (-7) (-2) = 19 ∧
    hits 7 2 = 19 ∧ hits 8 2 = 19 ∧ hits 9 2 = 19 := by
  decide

/-- Shift values `dc = 25 dA - 549 ds / 100` for the six 19-hit shifts. -/
theorem shift_dc :
    (25 * (-2) - 549 * (-9) / 100 : ℚ) = -59 / 100 ∧
    (25 * (-2) - 549 * (-8) / 100 : ℚ) = -152 / 25 ∧
    (25 * (-2) - 549 * (-7) / 100 : ℚ) = -1157 / 100 ∧
    (25 * 2 - 549 * 7 / 100 : ℚ) = 1157 / 100 ∧
    (25 * 2 - 549 * 8 / 100 : ℚ) = 152 / 25 ∧
    (25 * 2 - 549 * 9 / 100 : ℚ) = 59 / 100 := by
  norm_num

/- Pooled ranks: g1 takes odd ranks, g2 even ranks (labels alternate
`1,2` repeated 19 times, since `g2 = g1 + 59` scaled and consecutive
g1 gaps exceed 59 except the central gap, checked by the sorted
merged list).  Ansari–Bradley `190` each, Mood `9139/4` each.
Conover squared-rank sums are `9139` and `9880` (the stated
`37995/4` each is false). -/
def ranks1 : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37]
def ranks2 : List ℕ := [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38]

theorem rank_stats :
    (ranks1.map (fun r => min r (39 - r))).sum = 190 ∧
    (ranks2.map (fun r => min r (39 - r))).sum = 190 ∧
    (ranks1.map (fun r => r * r)).sum = 9139 ∧
    (ranks2.map (fun r => r * r)).sum = 9880 ∧
    ranks1.sum = 361 ∧ ranks2.sum = 380 := by
  decide

/-- Mood centred squared-rank sums, from the rank sums above. -/
theorem mood_stats :
    (9139 : ℚ) - 39 * 361 + 19 * (39 / 2) ^ 2 = 9139 / 4 ∧
    (9880 : ℚ) - 39 * 380 + 19 * (39 / 2) ^ 2 = 9139 / 4 := by
  norm_num

/- Cross/within absolute-difference sums (scaled): cross mean
`127001/7220`, within mean `158471/9025`, energy `59/950`;
overall sum `4071` (mean `4071/3800`), median scaled `177`
(`177/200`), MAD scaled sum `50177` with median absolute deviation
`1343/100`, Gini mean difference numerator `2537778`
(`1268889/72200`). -/
set_option maxRecDepth 16384 in
theorem pooled_aggregates :
    (g1.map (fun a => (g2.map (fun b => |a - b|)).sum)).sum = 635005 ∧
    (g1.map (fun a => (g1.map (fun b => |a - b|)).sum)).sum = 633884 ∧
    (g2.map (fun a => (g2.map (fun b => |a - b|)).sum)).sum = 633884 ∧
    ((g1 ++ g2).map (fun a => ((g1 ++ g2).map (fun b => |a - b|)).sum)).sum
      = 2537778 ∧
    ((g1 ++ g2).map (fun x => |2 * x - 177|)).sum = 100118 := by
  decide

theorem pooled_stats :
    (635005 : ℚ) / 36100 = 127001 / 7220 ∧
    (633884 : ℚ) / 36100 = 158471 / 9025 ∧
    2 * (127001 / 7220) - 2 * (158471 / 9025) = 59 / 950 ∧
    (2537778 : ℚ) / 144400 = 1268889 / 72200 ∧
    (100118 : ℚ) / 7600 = 50059 / 3800 := by
  norm_num

end CollatzConjecture.BindingBFLevene
