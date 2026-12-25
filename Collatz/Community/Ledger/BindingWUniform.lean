import Mathlib

/-!
# Binding W-uniform / side-independence / lag / Kac / Hamming (abstract)

Exact-rational finite algebra for the cyclic first-nine word
`w = L S L L S L S L S` (only the first-nine word, not a full
18-gap centre sequence), with gap values `L = 76/25`, `S = 49/20`,
and the tent law `rho` uniform on `[225/41, 45/8]` with branches
`W = 41 rho - 225` (left) and `W = 225 - 40 rho` (right).
All stated values were exact-verified in rational arithmetic
before drafting.

Scope: abstract dictionary/tent algebra only. Persistence,
Gamma, coverage and any Collatz identification are explicit
consumer hypotheses, not proved here.
-/

namespace BindingWUniform

/-- Cyclic first-nine word, `true = L`, `false = S`. -/
def word : List Bool := [true, false, true, true, false, true, false, true, false]

/-- Gap values: `L = 76/25`, `S = 49/20`. -/
def vals : List ℚ := [76/25, 49/20, 76/25, 76/25, 49/20, 76/25, 49/20, 76/25, 49/20]

theorem mean_val : vals.sum / 9 = 25 / 9 := by norm_num [vals]

theorem var_val :
    (vals.map fun x => (x - 25/9)^2).sum / 9 = 3481 / 40500 := by
  norm_num [vals]

/-- Cyclic lag correlation at lag `r`. -/
def lagCorr (r : ℕ) : ℚ :=
  ((List.zip vals (vals.rotate r)).map fun p => (p.1 - 25/9) * (p.2 - 25/9)).sum
    / (9 * (3481 / 40500))

theorem lag_corrs :
    (List.range 9).map lagCorr
      = [1, -4/5, 11/20, -7/20, 1/10, 1/10, -7/20, 11/20, -4/5] := by
  decide +kernel

theorem lag_corr_sum : ((List.range 9).map lagCorr).sum = 0 := by
  rw [lag_corrs]; norm_num

/-- Cyclic adjacent pair counts `(LL, LS, SL, SS) = (1, 4, 4, 0)`. -/
theorem pair_counts :
    (List.zip word (word.rotate 1)).countP (fun p => p.1 && p.2) = 1 ∧
    (List.zip word (word.rotate 1)).countP (fun p => p.1 && !p.2) = 4 ∧
    (List.zip word (word.rotate 1)).countP (fun p => !p.1 && p.2) = 4 ∧
    (List.zip word (word.rotate 1)).countP (fun p => !p.1 && !p.2) = 0 := by
  decide +kernel

/-- Rotation Hamming distances. -/
theorem hamming :
    (List.range 9).map (fun r =>
      (List.zip word (word.rotate r)).countP (fun p => p.1 != p.2))
      = [0, 8, 2, 6, 4, 4, 6, 2, 8] := by
  decide +kernel

theorem hamming_sum :
    ((List.range 9).map (fun r =>
      (List.zip word (word.rotate r)).countP (fun p => p.1 != p.2))).sum = 40 := by
  rw [hamming]; norm_num

/-- `L` positions are `ceil(9j/5 - 3/5) mod 9` for `j = 0..4`. -/
theorem l_positions :
    (List.range 5).map (fun j => ((9 * j + 1) / 5) % 9) = [0, 2, 3, 5, 7] := by
  decide +kernel

/-- Kac return gaps: `L` gaps `2,1,2,2,2`; `S` gaps `3,2,2,2`. -/
theorem kac_gaps :
    (([0,2,3,5,7] : List ℕ).zip [2,3,5,7,9]).map (fun p => p.2 - p.1) = [2,1,2,2,2] ∧
    (([1,4,6,8] : List ℕ).zip [4,6,8,10]).map (fun p => p.2 - p.1) = [3,2,2,2] := by
  decide +kernel

/-- Cumulative gap-value discrepancy from the mean `25/9`, max `413/900`. -/
theorem discrepancy :
    List.foldl max 0
      [59/225, 59/900, 59/300, 413/900, 59/450, 59/150, 59/900, 59/180, (0 : ℚ)]
      = 413 / 900 := by
  norm_num

/-- After `S` the next gap is `76/25` surely (no `SS` pairs, above);
after `L` the next-gap mean/variance are `321/125`, `3481/62500`. -/
theorem after_l :
    ([49/20, 76/25, 49/20, 49/20, 49/20] : List ℚ).sum / 5 = 321 / 125 ∧
    (([49/20, 76/25, 49/20, 49/20, 49/20] : List ℚ).map
      fun x => (x - 321/125)^2).sum / 5 = 3481 / 62500 := by
  norm_num

/-- MA leakage `r(9-r)/(20 k^2)` numerator values for `r = 0..8`. -/
theorem ma_leakage_num :
    (List.range 9).map (fun r => (r * (9 - r) : ℚ) / 20)
      = [0, 2/5, 7/10, 9/10, 1, 1, 9/10, 7/10, 2/5] := by
  decide +kernel

/-! ## Tent law -/

/-- Support endpoints and peak of the tent. -/
theorem tent_support :
    (50/9 : ℚ) - 225/41 = 25/369 ∧ 45/8 - 50/9 = 5/72 ∧
    45/8 - 225/41 = 45/328 := by
  norm_num

/-- Side probabilities `40/81` (left) and `41/81` (right),
independent of `W` since both branch lengths scale linearly. -/
theorem side_probs :
    (25/369 : ℚ) / (45/328) = 40/81 ∧ (5/72 : ℚ) / (45/328) = 41/81 := by
  norm_num

/-- Triangle area under the tent: `125/656`. Mean of uniform rho. -/
theorem tent_area_mean :
    (1/2 : ℚ) * (45/328) * (25/9) = 125/656 ∧
    (225/41 + 45/8 : ℚ) / 2 = 3645/656 := by
  norm_num

/-- Branch inverses at width `W`. -/
def rhoL (W : ℚ) : ℚ := (225 + W) / 41
def rhoR (W : ℚ) : ℚ := (225 - W) / 40

theorem branch_gap (W : ℚ) :
    rhoR W - rhoL W = (45/328) * (1 - 9 * W / 25) := by
  unfold rhoL rhoR; ring

/-- Conditional variance of rho given `W`, weights `40/81, 41/81`:
max `125/26568` at `W = 0`, zero at `W = 25/9`. -/
theorem var_rho_given_W (W : ℚ) :
    (40/81 : ℚ) * (41/81) * (rhoR W - rhoL W)^2
      = (125/26568) * (1 - 9 * W / 25)^2 := by
  rw [branch_gap]; ring

theorem var_rho_given_W_le {W : ℚ} (h0 : 0 ≤ W) (h1 : W ≤ 25/9) :
    (40/81 : ℚ) * (41/81) * (rhoR W - rhoL W)^2 ≤ 125/26568 := by
  rw [var_rho_given_W]
  have h : (1 - 9 * W / 25)^2 ≤ 1 := by
    have h2 : 0 ≤ 1 - 9 * W / 25 := by linarith
    have h3 : 1 - 9 * W / 25 ≤ 1 := by linarith
    nlinarith
  nlinarith

/-- Conditional mean is affine in `W` with slope `-1/1640`, giving
`Cov(W, rho) = -125/318816` from `Var(W) = (25/9)^2/12`. -/
theorem cond_mean (W : ℚ) :
    (40/81 : ℚ) * rhoL W + (41/81) * rhoR W = 16405/2952 - W / 1640 := by
  unfold rhoL rhoR; ring

theorem cov_val :
    (-1/1640 : ℚ) * ((25/9)^2 / 12) = -125/318816 := by norm_num

/-- Survival function of uniform `W` on `[0, 25/9]`. -/
theorem survival (t : ℚ) :
    (25/9 - t) / (25/9) = 1 - 9 * t / 25 := by ring

/-- Moments of uniform `W` on `[0, 25/9]` via the density `9/25`. -/
theorem w_moment (k : ℕ) :
    (9/25 : ℝ) * ∫ t in (0 : ℝ)..(25/9), t ^ k
      = (25/9 : ℝ) ^ k / (k + 1) := by
  rw [integral_pow]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

end BindingWUniform
