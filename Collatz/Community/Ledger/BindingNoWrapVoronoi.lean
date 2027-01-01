import Mathlib

/-!
# Binding no-wrap / mod-25 / DFT-repeat / Voronoi / asymmetry: exact core

Abstract exact-rational finite algebra only.  For
`c s A = 25 * A - (549 / 100) * s`, `s = 8..25`, `A = 0..s`, the binding
values `|c| <= 1049 / 40` are the 38 sorted rationals `vals`; their 19
pair centres are `centres`.  This file proves: the centre gaps are the
9-word `LSLLSLSLS` (`L = 76 / 25`, `S = 49 / 20`) repeated twice, summing
to `50`, with `p 18 - p 0 = 50` and wrap gap `-25` (no wrap); the mod-25
repeat structure `p (j+9) = p j + 25` and `vals (j+18) = vals j + 25`
(hence the stated residue multiplicities); the DFT repeat consequence
for the integer-scaled gap word (odd modes vanish, even modes double);
the Voronoi width lists and covering radii; pair quantization error
`59 / 200` (MSE `3481 / 40000`); `s`- and `A`-multiplicities; and
mean minus median `177 / 950` with the exact period-9 discrepancy list.

Scope: the goal's discrepancy mean/variance constants are stated without
a pinned discrepancy definition, so this file proves the exact
discrepancy list for `p j - (p 0 + (50/18) * j)` and its repetition
instead of those constants.  No Collatz identification, no coverage
(`lean-647421c29819`), no persistence/Gamma claim.
-/

namespace BindingNoWrapVoronoi

/-- The 38 sorted binding values. -/
def vals : List ℚ := [(-2441 / 100 : ℚ), (-1191 / 50 : ℚ), (-2137 / 100 : ℚ), (-1039 / 50 : ℚ), (-473 / 25 : ℚ), (-1833 / 100 : ℚ), (-397 / 25 : ℚ), (-1529 / 100 : ℚ), (-321 / 25 : ℚ), (-49 / 4 : ℚ), (-1039 / 100 : ℚ), (-49 / 5 : ℚ), (-147 / 20 : ℚ), (-169 / 25 : ℚ), (-49 / 10 : ℚ), (-431 / 100 : ℚ), (-93 / 50 : ℚ), (-127 / 100 : ℚ), (59 / 100 : ℚ), (59 / 50 : ℚ), (363 / 100 : ℚ), (211 / 50 : ℚ), (152 / 25 : ℚ), (667 / 100 : ℚ), (228 / 25 : ℚ), (971 / 100 : ℚ), (304 / 25 : ℚ), (51 / 4 : ℚ), (1461 / 100 : ℚ), (76 / 5 : ℚ), (353 / 20 : ℚ), (456 / 25 : ℚ), (201 / 10 : ℚ), (2069 / 100 : ℚ), (1157 / 50 : ℚ), (2373 / 100 : ℚ), (2559 / 100 : ℚ), (1309 / 50 : ℚ)]

/-- The `(s, A)` pairs producing `vals`, in the same order. -/
def pairs : List (ℕ × ℕ) := [(9, 1), (18, 3), (13, 2), (22, 4), (8, 1), (17, 3), (12, 2), (21, 4), (16, 3), (25, 5), (11, 2), (20, 4), (15, 3), (24, 5), (10, 2), (19, 4), (14, 3), (23, 5), (9, 2), (18, 4), (13, 3), (22, 5), (8, 2), (17, 4), (12, 3), (21, 5), (16, 4), (25, 6), (11, 3), (20, 5), (15, 4), (24, 6), (10, 3), (19, 5), (14, 4), (23, 6), (9, 3), (18, 5)]

/-- The 19 pair centres. -/
def centres : List ℚ := [(-4823 / 200 : ℚ), (-843 / 40 : ℚ), (-149 / 8 : ℚ), (-3117 / 200 : ℚ), (-2509 / 200 : ℚ), (-2019 / 200 : ℚ), (-1411 / 200 : ℚ), (-921 / 200 : ℚ), (-313 / 200 : ℚ), (177 / 200 : ℚ), (157 / 40 : ℚ), (51 / 8 : ℚ), (1883 / 200 : ℚ), (2491 / 200 : ℚ), (2981 / 200 : ℚ), (3589 / 200 : ℚ), (4079 / 200 : ℚ), (4687 / 200 : ℚ), (5177 / 200 : ℚ)]

/-- Centre gaps. -/
def gaps : List ℚ := [(76 / 25 : ℚ), (49 / 20 : ℚ), (76 / 25 : ℚ), (76 / 25 : ℚ), (49 / 20 : ℚ), (76 / 25 : ℚ), (49 / 20 : ℚ), (76 / 25 : ℚ), (49 / 20 : ℚ), (76 / 25 : ℚ), (49 / 20 : ℚ), (76 / 25 : ℚ), (76 / 25 : ℚ), (49 / 20 : ℚ), (76 / 25 : ℚ), (49 / 20 : ℚ), (76 / 25 : ℚ), (49 / 20 : ℚ)]

/-- Voronoi widths of the centres (half adjacent gaps; half-gap at ends). -/
def centreWidths : List ℚ := [(38 / 25 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (76 / 25 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (76 / 25 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (549 / 200 : ℚ), (49 / 40 : ℚ)]

/-- Voronoi widths of the binding values. -/
def valWidths : List ℚ := [(59 / 200 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (49 / 40 : ℚ), (49 / 40 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (49 / 40 : ℚ), (49 / 40 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (49 / 40 : ℚ), (49 / 40 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (49 / 40 : ℚ), (49 / 40 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (49 / 40 : ℚ), (49 / 40 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (49 / 40 : ℚ), (49 / 40 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (49 / 40 : ℚ), (49 / 40 : ℚ), (38 / 25 : ℚ), (38 / 25 : ℚ), (49 / 40 : ℚ), (49 / 40 : ℚ), (59 / 200 : ℚ)]

/-- Discrepancy of centres from the uniform `50/18` grid. -/
def disc : List ℚ := [(0 : ℚ), (59 / 225 : ℚ), (-59 / 900 : ℚ), (59 / 300 : ℚ), (413 / 900 : ℚ), (59 / 450 : ℚ), (59 / 150 : ℚ), (59 / 900 : ℚ), (59 / 180 : ℚ), (0 : ℚ), (59 / 225 : ℚ), (-59 / 900 : ℚ), (59 / 300 : ℚ), (413 / 900 : ℚ), (59 / 450 : ℚ), (59 / 150 : ℚ), (59 / 900 : ℚ), (59 / 180 : ℚ), (0 : ℚ)]

theorem vals_length : vals.length = 38 := by decide
theorem centres_length : centres.length = 19 := by decide

/-- Every listed pair indeed gives the listed binding value, inside radius. -/
theorem pairs_give_vals :
    pairs.map (fun pr => 25 * pr.2 - (549 / 100 : ℚ) * pr.1) = vals := by
  norm_num [pairs, vals]

theorem vals_within_radius : ∀ v ∈ vals, |v| ≤ 1049 / 40 := by
  decide +kernel

/-- Centres are the pair averages of consecutive binding values. -/
theorem centres_are_pair_averages :
    centres = (List.range 19).map
      (fun j => (vals[2 * j]! + vals[2 * j + 1]!) / 2) := by
  decide +kernel

/-- Gaps are consecutive centre differences, the word `LSLLSLSLS` twice. -/
theorem gaps_are_differences :
    gaps = (List.range 18).map (fun j => centres[j + 1]! - centres[j]!) := by
  decide +kernel

theorem gaps_repeat : gaps = gaps.take 9 ++ gaps.take 9 := by
  norm_num [gaps]

theorem gaps_sum : gaps.sum = 50 := by norm_num [gaps]

theorem centre_span : centres[18]! - centres[0]! = 50 := by
  norm_num [centres]

theorem wrap_gap : centres[0]! + 25 - centres[18]! = -25 := by
  norm_num [centres]

/-- Mod-25 repeat: centres shift by exactly `25` after 9 steps. -/
theorem centres_shift25 :
    centres.drop 9 = (centres.take 10).map (· + 25) := by
  norm_num [centres]

/-- Mod-25 repeat for binding values: shift by `25` after 18 steps.
Hence 18 residues, the first two with multiplicity 3, the rest 2. -/
theorem vals_shift25 :
    vals.drop 18 = (vals.take 20).map (· + 25) := by
  norm_num [vals]

theorem centre_widths_count :
    (centreWidths.filter (· = 549 / 200)).length = 15 ∧
    (centreWidths.filter (· = 76 / 25)).length = 2 ∧
    (centreWidths.filter (· = 38 / 25)).length = 1 ∧
    (centreWidths.filter (· = 49 / 40)).length = 1 := by
  decide +kernel

theorem val_widths_count :
    (valWidths.filter (· = 38 / 25)).length = 20 ∧
    (valWidths.filter (· = 49 / 40)).length = 16 ∧
    (valWidths.filter (· = 59 / 200)).length = 2 := by
  decide +kernel

/-- Covering radii: max centre width `76 / 25`, max value width `38 / 25`;
half-widths (covering radii) `38 / 25` and `49 / 40` respectively. -/
theorem covering_radii :
    (∀ w ∈ centreWidths, w ≤ 76 / 25) ∧ (∀ w ∈ valWidths, w ≤ 38 / 25) ∧
    (76 / 25 : ℚ) / 2 = 38 / 25 ∧ (49 / 20 : ℚ) / 2 = 49 / 40 := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩

/-- Pair quantization: each binding value is `59 / 200` from its centre. -/
theorem quantization_error :
    (List.range 19).map (fun j => |vals[2 * j]! - centres[j]!|) =
      List.replicate 19 (59 / 200) ∧
    (List.range 19).map (fun j => |vals[2 * j + 1]! - centres[j]!|) =
      List.replicate 19 (59 / 200) := by
  constructor <;> decide +kernel

theorem quantization_mse : (59 / 200 : ℚ) ^ 2 = 3481 / 40000 := by norm_num

/-- `s`-multiplicities: `s = 9, 18` occur 3 times, all others twice. -/
theorem s_counts :
    (pairs.filter (fun pr => pr.1 = 9)).length = 3 ∧
    (pairs.filter (fun pr => pr.1 = 18)).length = 3 ∧
    ∀ s ∈ List.range 18, s + 8 ≠ 9 → s + 8 ≠ 18 →
      (pairs.filter (fun pr => pr.1 = s + 8)).length = 2 := by
  decide

/-- `A`-multiplicities for `A = 1..6`: `2, 6, 10, 9, 8, 3`. -/
theorem a_counts :
    (List.range 6).map
      (fun a => (pairs.filter (fun pr => pr.2 = a + 1)).length) =
      [2, 6, 10, 9, 8, 3] := by
  decide

/-- Asymmetry: mean minus median of the centres is `177 / 950`. -/
theorem mean_minus_median :
    centres.sum / 19 - centres[9]! = 177 / 950 := by
  norm_num [centres]

/-- The discrepancy list repeats with period 9 (10th entry included). -/
theorem disc_repeat : disc.drop 9 = disc.take 10 := by
  norm_num [disc]

theorem disc_zero_count : (disc.filter (· = 0)).length = 3 := by decide +kernel

/-- Integer-scaled gap word (`100 * gaps`), `L = 304`, `S = 245`. -/
def gapsInt : List ℤ := [304, 245, 304, 304, 245, 304, 245, 304, 245, 304, 245, 304, 304, 245, 304, 245, 304, 245]

theorem gapsInt_repeat : gapsInt = gapsInt.take 9 ++ gapsInt.take 9 := by
  decide

/-- DFT sum of an integer word at `z`, starting at index `n`. -/
def dftFrom : ℕ → List ℤ → ℂ → ℂ
  | _, [], _ => 0
  | n, a :: l, z => a * z ^ n + dftFrom (n + 1) l z

theorem dftFrom_succ (n : ℕ) (l : List ℤ) (z : ℂ) :
    dftFrom (n + 1) l z = z * dftFrom n l z := by
  induction l generalizing n with
  | nil => simp [dftFrom]
  | cons x xs ih =>
      simp only [dftFrom, ih, pow_succ]
      ring

theorem dftFrom_append (n : ℕ) (a b : List ℤ) (z : ℂ) :
    dftFrom n (a ++ b) z = dftFrom n a z + z ^ a.length * dftFrom n b z := by
  induction a generalizing n with
  | nil => simp [dftFrom]
  | cons x xs ih =>
      simp only [List.cons_append, List.length_cons]
      rw [dftFrom, dftFrom, ih,
        dftFrom_succ n b z, pow_succ]
      ring

/-- DFT18 repeat consequence: at an odd mode (`z ^ 9 = -1`) the gap-word
DFT vanishes; at an even mode (`z ^ 9 = 1`) it doubles the 9-word DFT. -/
theorem dft_gap_word (z : ℂ) :
    dftFrom 0 gapsInt z =
      (1 + z ^ 9) * dftFrom 0 (gapsInt.take 9) z := by
  conv_lhs => rw [gapsInt_repeat]
  rw [dftFrom_append]
  have hlen : (gapsInt.take 9).length = 9 := by decide
  rw [hlen]
  ring

theorem dft_odd_mode_vanishes (z : ℂ) (hz : z ^ 9 = -1) :
    dftFrom 0 gapsInt z = 0 := by
  rw [dft_gap_word, hz]; norm_num

theorem dft_even_mode_doubles (z : ℂ) (hz : z ^ 9 = 1) :
    dftFrom 0 gapsInt z = 2 * dftFrom 0 (gapsInt.take 9) z := by
  rw [dft_gap_word, hz]; ring

end BindingNoWrapVoronoi
