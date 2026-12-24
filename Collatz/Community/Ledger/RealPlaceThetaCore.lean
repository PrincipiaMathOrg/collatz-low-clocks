import Mathlib.Tactic

-- Real-place black triangles, staged core (lean-a3e4b54dd842).
-- Signed fractional part th(j,l) of 3^(t+2j-2)/2^l, the 9x and 2x
-- recurrences modulo integers (the exact form usable in Tao Lemma
-- 7.4 steps 3-5), eps, RBad, and the white-strip fact.
-- NOT established: TaoGeom.Blk/Tri block assembly for RBad points,
-- and the (FL)/(D+) chain.  Collatz not proved; both open steps open.

namespace CollatzConjecture.RealPlaceThetaCore

/-- `eps = 1 / (100 * 18^5)`. -/
noncomputable def eps : ℝ := 1 / (100 * 18 ^ 5)

theorem eps_pos : 0 < eps := by unfold eps; positivity

theorem eps_lt_one : eps < 1 := by
  unfold eps; norm_num

theorem eps_value : eps = 1 / 188956800 := by
  unfold eps; norm_num

/-- Signed fractional part: distance to the nearest integer, signed. -/
noncomputable def signedFrac (x : ℝ) : ℝ := x - round x

theorem signedFrac_abs_le (x : ℝ) : |signedFrac x| ≤ 1 / 2 := by
  unfold signedFrac
  exact abs_sub_round x

theorem signedFrac_eq_sub_int (x : ℝ) :
    ∃ n : ℤ, signedFrac x = x - n := ⟨round x, rfl⟩

/-- White strip: a value in `(eps, 1/2)` is its own signed
    fractional part, hence not bad. -/
theorem signedFrac_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1 / 2) :
    signedFrac x = x := by
  unfold signedFrac
  rw [round_eq_zero_iff.mpr ⟨by linarith, h1⟩]
  simp

theorem not_bad_of_white {x : ℝ} (h0 : eps < x) (h1 : x < 1 / 2) :
    eps < |signedFrac x| := by
  rw [signedFrac_of_mem (le_of_lt (lt_trans eps_pos h0)) h1,
    abs_of_pos (lt_trans eps_pos h0)]
  exact h0

/-- Raw value `3^(t+2j-2) / 2^l` (natural exponent subtraction as in
    the part statement; intended for `j ≥ 1`). -/
noncomputable def raw (t j l : ℕ) : ℝ :=
  (3 : ℝ) ^ (t + 2 * j - 2) / 2 ^ l

/-- `th(j,l)`, signed fractional part of the raw value. -/
noncomputable def th (t j l : ℕ) : ℝ := signedFrac (raw t j l)

theorem th_abs_le (t j l : ℕ) : |th t j l| ≤ 1 / 2 :=
  signedFrac_abs_le _

theorem raw_pos (t j l : ℕ) : 0 < raw t j l := by
  unfold raw; positivity

/-- Raw recurrence in `j`: multiplying by `9` (for `j ≥ 1`, so the
    exponent `t+2j-2` increments by exactly `2`). -/
theorem raw_succ_j {t j l : ℕ} (hj : 1 ≤ j) :
    raw t (j + 1) l = 9 * raw t j l := by
  unfold raw
  have h : t + 2 * (j + 1) - 2 = (t + 2 * j - 2) + 2 := by omega
  rw [h, pow_add]
  ring

/-- Raw recurrence in `l`: halving. -/
theorem raw_succ_l (t j l : ℕ) :
    raw t j (l + 1) = raw t j l / 2 := by
  unfold raw
  rw [pow_succ]
  field_simp

/-- Theta recurrence in `j`, modulo an integer:
    `th(j+1,l) = 9 * th(j,l) - n` for some integer `n`. -/
theorem th_succ_j {t j l : ℕ} (hj : 1 ≤ j) :
    ∃ n : ℤ, th t (j + 1) l = 9 * th t j l - n := by
  obtain ⟨n, hn⟩ := signedFrac_eq_sub_int (raw t (j + 1) l)
  obtain ⟨m, hm⟩ := signedFrac_eq_sub_int (raw t j l)
  refine ⟨n - 9 * m, ?_⟩
  unfold th at *
  rw [hn, hm, raw_succ_j hj]
  push_cast
  ring

/-- Theta recurrence downward in `l`, modulo an integer:
    `th(j,l) = 2 * th(j,l+1) - n` for some integer `n`
    (the `theta(j,l-1) = 2 theta(j,l)` step, reindexed). -/
theorem th_succ_l (t j l : ℕ) :
    ∃ n : ℤ, th t j l = 2 * th t j (l + 1) - n := by
  obtain ⟨n, hn⟩ := signedFrac_eq_sub_int (raw t j l)
  obtain ⟨m, hm⟩ := signedFrac_eq_sub_int (raw t j (l + 1))
  refine ⟨n - 2 * m, ?_⟩
  unfold th at *
  rw [hn, hm, raw_succ_l]
  push_cast
  ring

/-- The `1 = 9 - 8` identity used in Tao Lemma 7.4 steps 3-5. -/
theorem nine_sub_eight (x : ℝ) : x = 9 * x - 8 * x := by ring

/-- Bad points below the line, as in the part statement. -/
def RBad (t j l : ℕ) : Prop :=
  |th t j l| ≤ eps ∧ (l : ℝ) < (t + 2 * j - 2 : ℕ) * (Real.log 3 / Real.log 2) - 1

theorem RBad_abs_le {t j l : ℕ} (h : RBad t j l) : |th t j l| ≤ eps := h.1

/-- White-strip exclusion: if the raw value itself lies in
    `(eps, 1/2)`, the point is not bad.  This is the location step
    replacing the Collatz-phase argument under the line. -/
theorem not_RBad_of_white {t j l : ℕ}
    (h0 : eps < raw t j l) (h1 : raw t j l < 1 / 2) :
    ¬ RBad t j l := by
  intro h
  exact absurd h.1 (not_le_of_gt (not_bad_of_white h0 h1))

/-- If `3^e / 2^l ∈ (eps, 1/2)` in raw form with `e = t+2j-2`, then
    `th` equals the raw value literally. -/
theorem th_eq_raw_of_white {t j l : ℕ}
    (h0 : eps < raw t j l) (h1 : raw t j l < 1 / 2) :
    th t j l = raw t j l :=
  signedFrac_of_mem (le_of_lt (lt_trans eps_pos h0)) h1

end CollatzConjecture.RealPlaceThetaCore
