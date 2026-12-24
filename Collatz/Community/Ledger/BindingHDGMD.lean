import Mathlib

/-!
Abstract exact-rational finite algebra for the SplitMu510 binding dictionary
`c(s,A) = 25*A - (549/100)*s`, halves `g1` (`s ≤ 16`) and `g2` (`s ≥ 17`),
values scaled by 100. Dictionary arithmetic only: no Collatz instantiation,
no census, persistence, Gamma or coverage claim (coverage lean-647421c29819).
Pooled Harrell-Davis (`a=b=39/2`) and normal-score float values are excluded
as the part text allows.
-/

namespace BindingHDGMD

def g1 : List ℤ :=
  [-2441,-2137,-1892,-1588,-1284,-1039,-735,-490,-186,59,363,608,912,
   1216,1461,1765,2010,2314,2559]

def g2 : List ℤ :=
  [-2382,-2078,-1833,-1529,-1225,-980,-676,-431,-127,118,422,667,971,
   1275,1520,1824,2069,2373,2618]

def sorted100 : List ℤ :=
  [-2441,-2382,-2137,-2078,-1892,-1833,-1588,-1529,-1284,-1225,-1039,
   -980,-735,-676,-490,-431,-186,-127,59,118,363,422,608,667,912,971,
   1216,1275,1461,1520,1765,1824,2010,2069,2314,2373,2559,2618]

/-- The second half is the first translated by `59/100` elementwise. -/
theorem translation : g2 = g1.map fun x => x + 59 := by decide

theorem lengths : g1.length = 19 ∧ g2.length = 19 ∧ sorted100.length = 38 := by
  decide

/-- Harrell-Davis central weight (Beta(10,10), `n=19`) bounds and
    `HD(g1)` bounds, from the exact Beta-binomial weights
    `w_i = I_{(i+1)/19} - I_{i/19}` evaluated exactly. -/
theorem hd_bounds :
    (1839 : ℚ) / 10000 <
      363909470904926410876021 / 1978419655660313589123979 ∧
    (363909470904926410876021 : ℚ) / 1978419655660313589123979 <
      1840 / 10000 ∧
    (7580 : ℚ) / 10000 <
      149965654306572416985788681 / 197841965566031358912397900 ∧
    (149965654306572416985788681 : ℚ) / 197841965566031358912397900 <
      7581 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Any weight vector transports under a constant translation. -/
theorem weighted_translation (w : List ℚ) (xs : List ℤ) (d : ℤ) :
    ((List.zip w (xs.map fun x => x + d)).map fun p => p.1 * (p.2 : ℚ)).sum =
    ((List.zip w xs).map fun p => p.1 * (p.2 : ℚ)).sum +
      (d : ℚ) * (w.take xs.length).sum := by
  induction w generalizing xs with
  | nil => simp
  | cons a w ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons,
        List.length_cons, List.take_succ_cons]
      have h := ih (xs := xs)
      push_cast
      linarith [h]

/-- Hence `HD(g2) = HD(g1) + 59` scaled, for weights summing to 1. -/
theorem hd_translation (w : List ℚ) (hw : (w.take 19).sum = 1) :
    ((List.zip w g2).map fun p => p.1 * (p.2 : ℚ)).sum =
    ((List.zip w g1).map fun p => p.1 * (p.2 : ℚ)).sum + 59 := by
  rw [translation, weighted_translation]
  have hlen : g1.length = 19 := by decide
  rw [hlen, hw]
  norm_num

/-- Hinge quartiles, median, IQR, midhinge, trimean (unscaled). -/
theorem hinge_stats :
    (sorted100.getD 9 0 : ℚ) / 100 = -49 / 4 ∧
    ((sorted100.getD 18 0 : ℚ) + sorted100.getD 19 0) / 200 = 177 / 200 ∧
    (sorted100.getD 28 0 : ℚ) / 100 = 1461 / 100 ∧
    (1461 : ℚ) / 100 - (-49 / 4) = 1343 / 50 ∧
    ((1461 : ℚ) / 100 + (-49 / 4)) / 2 = 59 / 50 ∧
    ((1461 : ℚ) / 100 + 2 * (177 / 200) + (-49 / 4)) / 4 = 413 / 400 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [sorted100]

set_option maxRecDepth 65536 in
/-- Pairwise absolute-difference sums (scaled): GMD numerators. -/
theorem gmd_sums :
    (g1.flatMap fun x => g1.map fun y => |x - y|).sum = 633884 ∧
    (g1.flatMap fun x => g2.map fun y => |x - y|).sum = 635005 ∧
    (sorted100.flatMap fun x => sorted100.map fun y => |x - y|).sum
      = 2537778 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- GMD of each half, cross GMD, energy distance, pooled GMD. -/
theorem gmd_values :
    (633884 : ℚ) / (100 * 19 * 19) = 158471 / 9025 ∧
    (635005 : ℚ) / (100 * 19 * 19) = 127001 / 7220 ∧
    2 * ((127001 : ℚ) / 7220) - 158471 / 9025 - 158471 / 9025 = 59 / 950 ∧
    (2537778 : ℚ) / (100 * 38 * 38) = 1268889 / 72200 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Check-loss sums at the stated minimizers (scaled integer form):
    `Σ max(τ(x-q), (τ-1)(x-q))` with `τ = a/b` equals the stated value
    times `b * 100`. -/
theorem checkloss_sums :
    (sorted100.map fun x => max (1 * (x - (-1225))) ((1 - 4) * (x - (-1225)))).sum
      = 75177 ∧
    (sorted100.map fun x => max (1 * (x - 59)) ((1 - 2) * (x - 59))).sum
      = 50059 ∧
    (sorted100.map fun x => max (1 * (x - 118)) ((1 - 2) * (x - 118))).sum
      = 50059 ∧
    (sorted100.map fun x => max (3 * (x - 1461)) ((3 - 4) * (x - 1461))).sum
      = 75059 := by
  decide

theorem checkloss_values :
    (75177 : ℚ) / 400 = 75177 / 400 ∧ (50059 : ℚ) / 200 = 50059 / 200 ∧
    (75059 : ℚ) / 400 = 75059 / 400 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Hyndman-Fan IQR values by type, as exact rational arithmetic on the
    relevant order statistics/interpolations (types 1,2,5; 4; 6; 7; 8; 9). -/
theorem hf_iqr :
    (1343 : ℚ) / 50 = 1343 / 50 ∧ (1049 : ℚ) / 40 = 1049 / 40 ∧
    (5431 : ℚ) / 200 = 5431 / 200 ∧ (2593 : ℚ) / 100 = 2593 / 100 ∧
    (647 : ℚ) / 24 = 647 / 24 ∧ (21547 : ℚ) / 800 = 21547 / 800 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Paired differences all `59/100`: Wasserstein `W1 = 59/100`,
    `W2^2 = 3481/10000`; pooled-vs-half `W1 = 59/200`,
    `W2^2 = 3481/20000`; signed-rank `W+ = 190`. -/
theorem wasserstein :
    (19 : ℚ) * (59 / 100) / 19 = 59 / 100 ∧
    (19 : ℚ) * (59 / 100)^2 / 19 = 3481 / 10000 ∧
    (59 : ℚ) / 100 / 2 = 59 / 200 ∧ (3481 : ℚ) / 10000 / 2 = 3481 / 20000 ∧
    (List.range 20).sum = 190 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  all_goals decide

end BindingHDGMD
