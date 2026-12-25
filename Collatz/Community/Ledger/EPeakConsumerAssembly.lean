import Mathlib

/-!
E_peak consumer assembly (abstract-conditional).

Source part `lean-bdafd4400d0e`: with `s ≥ 16`, `delta ≥ 2`,
`t ≥ 0`, `j ≥ 6`, `i = s + 2 - j ≥ 0`, `w = Uc / V`, `q = K * V`
and `theta = (f_j - E) * V`, assemble the regime peak bounds into
the single consumer bound `theta ≤ Theta i t w q`, where

* `i = 0`:            `13/6 + 0.0715/w`
* `i = 1`:            `2.430` (`t = 0`), `2.405` (`t ≥ 1`)
* `i = 2`:            `3.037` (`t = 0`), `2.960` (`t ≥ 1`)
* `i = 3`:            `3.731` (`t = 0`), `3.502` (`t ≥ 1`)
* `i = 4`, `t = 0`:   `33/8`
* `i = 4`, `t ≥ 1`, or `i ≥ 5`:
  `max (3/2 + 0.0715/w) (3 - 3q/8 + 0.0699/w)`.

Assembly only, as the part directs: the regime peak bounds
themselves (inputs `lean-5ebe70f7c334`, `lean-a461b7154a56`,
`lean-b8af73ae8066`, `lean-dd71a23ce2d7`, `lean-39f751e61459`)
are explicit hypotheses here and are NOT reproved or claimed
Lean-established.  Decimals are exact fractions
(`0.0715 = 143/2000`, `0.0699 = 699/10000`, etc.).

Exclusion content: under those regime inputs, `theta` exceeding
the table value is impossible in every regime; in particular
`theta > 33/8` excludes all of `i ∈ {1,2,3}` and the
`i = 4, t = 0` regime, leaving only `i = 0` or the tail regime.
The Q(B)/ChartAsk bridge and both open Collatz steps remain
unproved.
-/

namespace CollatzConjecture.EPeakConsumerAssembly

/-- The consumer table `Theta i t w q` (exact fractions). -/
noncomputable def Theta (i t : ℕ) (w q : ℝ) : ℝ :=
  if i = 0 then 13 / 6 + (143 / 2000) / w
  else if i = 1 then (if t = 0 then 243 / 100 else 481 / 200)
  else if i = 2 then (if t = 0 then 3037 / 1000 else 74 / 25)
  else if i = 3 then (if t = 0 then 3731 / 1000 else 1751 / 500)
  else if i = 4 ∧ t = 0 then 33 / 8
  else max (3 / 2 + (143 / 2000) / w) (3 - 3 * q / 8 + (699 / 10000) / w)

/-- Regime index `0..8` of the nine-cell partition. -/
def regime (i t : ℕ) : ℕ :=
  if i = 0 then 0
  else if i = 1 ∧ t = 0 then 1
  else if i = 1 then 2
  else if i = 2 ∧ t = 0 then 3
  else if i = 2 then 4
  else if i = 3 ∧ t = 0 then 5
  else if i = 3 then 6
  else if i = 4 ∧ t = 0 then 7
  else 8

theorem regime_le (i t : ℕ) : regime i t ≤ 8 := by
  unfold regime
  split_ifs <;> omega

/-- The partition is exhaustive: every `(i, t)` lies in exactly
one named cell (disjointness is by the `regime` value). -/
theorem regime_cases (i t : ℕ) :
    (i = 0 ∧ regime i t = 0) ∨
    (i = 1 ∧ t = 0 ∧ regime i t = 1) ∨
    (i = 1 ∧ t ≠ 0 ∧ regime i t = 2) ∨
    (i = 2 ∧ t = 0 ∧ regime i t = 3) ∨
    (i = 2 ∧ t ≠ 0 ∧ regime i t = 4) ∨
    (i = 3 ∧ t = 0 ∧ regime i t = 5) ∨
    (i = 3 ∧ t ≠ 0 ∧ regime i t = 6) ∨
    (i = 4 ∧ t = 0 ∧ regime i t = 7) ∨
    ((i = 4 ∧ t ≠ 0) ∨ 5 ≤ i) ∧ regime i t = 8 := by
  unfold regime
  by_cases h0 : i = 0
  · exact Or.inl ⟨h0, by simp [h0]⟩
  by_cases h1 : i = 1
  · by_cases ht : t = 0
    · exact Or.inr (Or.inl ⟨h1, ht, by simp [h0, h1, ht]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, ht, by simp [h0, h1, ht]⟩))
  by_cases h2 : i = 2
  · by_cases ht : t = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, ht, by simp [h0, h1, h2, ht]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, ht, by simp [h0, h1, h2, ht]⟩))))
  by_cases h3 : i = 3
  · by_cases ht : t = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, ht, by simp [h0, h1, h2, h3, ht]⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, ht, by simp [h0, h1, h2, h3, ht]⟩))))))
  by_cases h4 : i = 4 ∧ t = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.1, h4.2, by simp [h0, h1, h2, h3, h4]⟩)))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)))))))
    · by_cases hi4 : i = 4
      · exact Or.inl ⟨hi4, fun ht => h4 ⟨hi4, ht⟩⟩
      · exact Or.inr (by omega)
    · simp [h0, h1, h2, h3, h4]

/-- `Theta` on each named cell. -/
theorem Theta_i0 (t : ℕ) (w q : ℝ) :
    Theta 0 t w q = 13 / 6 + (143 / 2000) / w := by simp [Theta]

theorem Theta_i1_t0 (w q : ℝ) : Theta 1 0 w q = 243 / 100 := by
  norm_num [Theta]

theorem Theta_i1_tpos {t : ℕ} (ht : t ≠ 0) (w q : ℝ) :
    Theta 1 t w q = 481 / 200 := by simp [Theta, ht]

theorem Theta_i2_t0 (w q : ℝ) : Theta 2 0 w q = 3037 / 1000 := by
  norm_num [Theta]

theorem Theta_i2_tpos {t : ℕ} (ht : t ≠ 0) (w q : ℝ) :
    Theta 2 t w q = 74 / 25 := by simp [Theta, ht]

theorem Theta_i3_t0 (w q : ℝ) : Theta 3 0 w q = 3731 / 1000 := by
  norm_num [Theta]

theorem Theta_i3_tpos {t : ℕ} (ht : t ≠ 0) (w q : ℝ) :
    Theta 3 t w q = 1751 / 500 := by simp [Theta, ht]

theorem Theta_i4_t0 (w q : ℝ) : Theta 4 0 w q = 33 / 8 := by
  norm_num [Theta]

theorem Theta_tail {i t : ℕ} (h : (i = 4 ∧ t ≠ 0) ∨ 5 ≤ i) (w q : ℝ) :
    Theta i t w q =
      max (3 / 2 + (143 / 2000) / w) (3 - 3 * q / 8 + (699 / 10000) / w) := by
  unfold Theta
  rcases h with ⟨rfl, ht⟩ | hi
  · simp [ht]
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    have h4 : ¬(i = 4 ∧ t = 0) := by omega
    simp [h0, h1, h2, h3, h4]

/-- The `t ≥ 1` entries are strictly below the `t = 0` entries
for `i = 1, 2, 3`, and every constant entry is at most `33/8`,
with equality only at `i = 4, t = 0`. -/
theorem table_order :
    (481 / 200 : ℝ) < 243 / 100 ∧ (74 / 25 : ℝ) < 3037 / 1000 ∧
    (1751 / 500 : ℝ) < 3731 / 1000 ∧ (243 / 100 : ℝ) < 33 / 8 ∧
    (3037 / 1000 : ℝ) < 33 / 8 ∧ (3731 / 1000 : ℝ) < 33 / 8 := by
  norm_num

/-- Main assembly: regime peak bounds (explicit hypotheses,
cited inputs not reproved) imply the single consumer bound
`theta ≤ Theta i t w q` in every regime. -/
theorem theta_le_Theta {i t : ℕ} {w q theta : ℝ}
    (h0 : i = 0 → theta ≤ 13 / 6 + (143 / 2000) / w)
    (h1 : i = 1 ∧ t = 0 → theta ≤ 243 / 100)
    (h1' : i = 1 ∧ t ≠ 0 → theta ≤ 481 / 200)
    (h2 : i = 2 ∧ t = 0 → theta ≤ 3037 / 1000)
    (h2' : i = 2 ∧ t ≠ 0 → theta ≤ 74 / 25)
    (h3 : i = 3 ∧ t = 0 → theta ≤ 3731 / 1000)
    (h3' : i = 3 ∧ t ≠ 0 → theta ≤ 1751 / 500)
    (h4 : i = 4 ∧ t = 0 → theta ≤ 33 / 8)
    (htail : ((i = 4 ∧ t ≠ 0) ∨ 5 ≤ i) →
      theta ≤ max (3 / 2 + (143 / 2000) / w)
        (3 - 3 * q / 8 + (699 / 10000) / w)) :
    theta ≤ Theta i t w q := by
  rcases regime_cases i t with
    ⟨hi, -⟩ | ⟨hi, ht, -⟩ | ⟨hi, ht, -⟩ | ⟨hi, ht, -⟩ | ⟨hi, ht, -⟩ |
    ⟨hi, ht, -⟩ | ⟨hi, ht, -⟩ | ⟨hi, ht, -⟩ | ⟨h, -⟩
  · subst hi; rw [Theta_i0]; exact h0 rfl
  · subst hi; subst ht; rw [Theta_i1_t0]; exact h1 ⟨rfl, rfl⟩
  · subst hi; rw [Theta_i1_tpos ht]; exact h1' ⟨rfl, ht⟩
  · subst hi; subst ht; rw [Theta_i2_t0]; exact h2 ⟨rfl, rfl⟩
  · subst hi; rw [Theta_i2_tpos ht]; exact h2' ⟨rfl, ht⟩
  · subst hi; subst ht; rw [Theta_i3_t0]; exact h3 ⟨rfl, rfl⟩
  · subst hi; rw [Theta_i3_tpos ht]; exact h3' ⟨rfl, ht⟩
  · subst hi; subst ht; rw [Theta_i4_t0]; exact h4 ⟨rfl, rfl⟩
  · rw [Theta_tail h]; exact htail h

/-- Exclusion form: under the same regime inputs, exceeding the
table is impossible. -/
theorem not_theta_gt_Theta {i t : ℕ} {w q theta : ℝ}
    (h0 : i = 0 → theta ≤ 13 / 6 + (143 / 2000) / w)
    (h1 : i = 1 ∧ t = 0 → theta ≤ 243 / 100)
    (h1' : i = 1 ∧ t ≠ 0 → theta ≤ 481 / 200)
    (h2 : i = 2 ∧ t = 0 → theta ≤ 3037 / 1000)
    (h2' : i = 2 ∧ t ≠ 0 → theta ≤ 74 / 25)
    (h3 : i = 3 ∧ t = 0 → theta ≤ 3731 / 1000)
    (h3' : i = 3 ∧ t ≠ 0 → theta ≤ 1751 / 500)
    (h4 : i = 4 ∧ t = 0 → theta ≤ 33 / 8)
    (htail : ((i = 4 ∧ t ≠ 0) ∨ 5 ≤ i) →
      theta ≤ max (3 / 2 + (143 / 2000) / w)
        (3 - 3 * q / 8 + (699 / 10000) / w)) :
    ¬ Theta i t w q < theta :=
  not_lt.mpr (theta_le_Theta h0 h1 h1' h2 h2' h3 h3' h4 htail)

/-- Sharp-constant exclusion: `theta > 33/8` (the largest
constant table entry) forces `i = 0` or the tail regime; the
`i ∈ {1,2,3}` cells and `i = 4, t = 0` are all excluded. -/
theorem gt_max_const_forces {i t : ℕ} {w q theta : ℝ}
    (h1 : i = 1 ∧ t = 0 → theta ≤ 243 / 100)
    (h1' : i = 1 ∧ t ≠ 0 → theta ≤ 481 / 200)
    (h2 : i = 2 ∧ t = 0 → theta ≤ 3037 / 1000)
    (h2' : i = 2 ∧ t ≠ 0 → theta ≤ 74 / 25)
    (h3 : i = 3 ∧ t = 0 → theta ≤ 3731 / 1000)
    (h3' : i = 3 ∧ t ≠ 0 → theta ≤ 1751 / 500)
    (h4 : i = 4 ∧ t = 0 → theta ≤ 33 / 8)
    (hgt : 33 / 8 < theta) :
    i = 0 ∨ ((i = 4 ∧ t ≠ 0) ∨ 5 ≤ i) := by
  rcases regime_cases i t with
    ⟨hi, -⟩ | ⟨hi, ht, -⟩ | ⟨hi, ht, -⟩ | ⟨hi, ht, -⟩ | ⟨hi, ht, -⟩ |
    ⟨hi, ht, -⟩ | ⟨hi, ht, -⟩ | ⟨hi, ht, -⟩ | ⟨h, -⟩
  · exact Or.inl hi
  · have := h1 ⟨hi, ht⟩; norm_num at this hgt; linarith
  · have := h1' ⟨hi, ht⟩; norm_num at this hgt; linarith
  · have := h2 ⟨hi, ht⟩; norm_num at this hgt; linarith
  · have := h2' ⟨hi, ht⟩; norm_num at this hgt; linarith
  · have := h3 ⟨hi, ht⟩; norm_num at this hgt; linarith
  · have := h3' ⟨hi, ht⟩; norm_num at this hgt; linarith
  · have := h4 ⟨hi, ht⟩; linarith
  · exact Or.inr h

end CollatzConjecture.EPeakConsumerAssembly
