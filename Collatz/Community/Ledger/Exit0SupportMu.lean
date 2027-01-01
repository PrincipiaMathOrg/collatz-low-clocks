import Mathlib

/-!
# exit0 support and mu identity

Finite support identities from n-7cd3607c14 §1, with the tree/census
definitions replaced by explicit hypotheses (census constants and the
pruning rule are hypotheses, not proved here):

* `v = 0` forces every descendant differ-count `db ≥ 1`, so a pruned
  weight summed only over `db = 0` terms is zero.
* Pruning at step `t ∈ {1,2,3,4}` needs `sa + o < d_a` or `sh + o < d_h`
  with `o ≥ 0` and deadline increments `d ≤ 3`; hence
  `min sa sh ≥ 3` forces the pruned weight to be zero.  For steps
  `t ≤ 3` the increment bound is `d ≤ 2`, so `min sa sh ≥ 2` already
  kills those steps.
* Deadline increments for `bmin L = ⌊p L⌋ + 1` with `0 < p < 2/3`
  (in particular `p = log₃ 2 ≈ 0.6309`): `bmin (L+t) - bmin L ≤ 2`
  for `t ≤ 3` and `≤ 3` for `t = 4`.
* `mu = min (sa + 1 - {x}) (sh + 1 - {y})` lies in
  `(min sa sh, min sa sh + 1]`.

Connection to Collatz: these pin the exit0 channel to low-slack /
discounted-mu mass toward a uniform `F'` floor, `StepOnS`, and
`noDivergentOrbit`/`noNontrivialCycle`.  They prove no uniform floor,
no descent, and neither callback nor ChartAsk is discharged.
-/

namespace Exit0SupportMu

/-- Deadline function `bmin L = ⌊p * L⌋ + 1`. -/
noncomputable def bmin (p : ℝ) (L : ℕ) : ℤ := ⌊p * L⌋ + 1

/-- Deadline increments are at most `2` for `t ≤ 3` when `0 < p < 2/3`. -/
theorem bmin_sub_le_two {p : ℝ} (hp0 : 0 < p) (hp : p < 2 / 3)
    (L t : ℕ) (ht : t ≤ 3) :
    bmin p (L + t) - bmin p L ≤ 2 := by
  unfold bmin
  have h1 : p * ((L + t : ℕ) : ℝ) < p * L + 2 := by
    push_cast
    have ht' : (t : ℝ) ≤ 3 := by exact_mod_cast ht
    nlinarith [hp0, hp, ht', Nat.cast_nonneg (α := ℝ) L]
  have h2 : ⌊p * ((L + t : ℕ) : ℝ)⌋ ≤ ⌊p * L⌋ + 2 := by
    by_contra hcon
    push Not at hcon
    have hA : (⌊p * ((L + t : ℕ) : ℝ)⌋ : ℝ) ≤ p * ((L + t : ℕ) : ℝ) :=
      Int.floor_le _
    have hB : p * (L : ℝ) < ⌊p * (L : ℝ)⌋ + 1 := Int.lt_floor_add_one _
    have hzi : ⌊p * (L : ℝ)⌋ + 3 ≤ ⌊p * ((L + t : ℕ) : ℝ)⌋ := by omega
    have hcast : (⌊p * (L : ℝ)⌋ : ℝ) + 3 ≤ ⌊p * ((L + t : ℕ) : ℝ)⌋ := by
      exact_mod_cast hzi
    linarith
  omega

/-- Deadline increment at `t = 4` is at most `3` when `0 < p < 3/4`. -/
theorem bmin_sub_four_le_three {p : ℝ} (hp0 : 0 < p) (hp : p < 3 / 4)
    (L : ℕ) :
    bmin p (L + 4) - bmin p L ≤ 3 := by
  unfold bmin
  have h1 : p * ((L + 4 : ℕ) : ℝ) < p * L + 3 := by
    push_cast
    nlinarith [hp0, hp, Nat.cast_nonneg (α := ℝ) L]
  have h2 : ⌊p * ((L + 4 : ℕ) : ℝ)⌋ ≤ ⌊p * L⌋ + 3 := by
    by_contra hcon
    push Not at hcon
    have hA : (⌊p * ((L + 4 : ℕ) : ℝ)⌋ : ℝ) ≤ p * ((L + 4 : ℕ) : ℝ) :=
      Int.floor_le _
    have hB : p * (L : ℝ) < ⌊p * (L : ℝ)⌋ + 1 := Int.lt_floor_add_one _
    have hzi : ⌊p * (L : ℝ)⌋ + 4 ≤ ⌊p * ((L + 4 : ℕ) : ℝ)⌋ := by omega
    have hcast : (⌊p * (L : ℝ)⌋ : ℝ) + 4 ≤ ⌊p * ((L + 4 : ℕ) : ℝ)⌋ := by
      exact_mod_cast hzi
    linarith
  omega

/-- The mu identity: `min (sa + 1 - {x}) (sh + 1 - {y})` lies in
`(min sa sh, min sa sh + 1]`. -/
theorem mu_mem (sa sh : ℤ) (x y : ℝ) :
    (min sa sh : ℝ) < min (sa + 1 - Int.fract x) (sh + 1 - Int.fract y) ∧
    min (sa + 1 - Int.fract x) (sh + 1 - Int.fract y) ≤ (min sa sh : ℝ) + 1 := by
  have hfx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfx1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfy0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hfy1 : Int.fract y < 1 := Int.fract_lt_one y
  constructor
  · apply lt_min
    · have : (min sa sh : ℝ) ≤ sa := by exact_mod_cast min_le_left sa sh
      linarith
    · have : (min sa sh : ℝ) ≤ sh := by exact_mod_cast min_le_right sa sh
      linarith
  · rcases le_total sa sh with h | h
    · have hmin : min (sa : ℝ) (sh : ℝ) = sa := by
        apply min_eq_left; exact_mod_cast h
      rw [hmin]
      apply min_le_of_left_le
      linarith
    · have hmin : min (sa : ℝ) (sh : ℝ) = sh := by
        apply min_eq_right; exact_mod_cast h
      rw [hmin]
      apply min_le_of_right_le
      linarith

/-- Abstract exit0: a finite sum of pruned weights over steps, where a
nonzero term requires the pruning inequality on one side. -/
theorem exit0_eq_zero_of_min_slack_ge_three
    (w : ℕ → ℝ) (sa sh : ℤ) (oa oh da dh : ℕ → ℤ)
    (hmin : 3 ≤ min sa sh)
    (hoa : ∀ t, 0 ≤ oa t) (hoh : ∀ t, 0 ≤ oh t)
    (hda : ∀ t ∈ Finset.range 4, da t ≤ 3)
    (hdh : ∀ t ∈ Finset.range 4, dh t ≤ 3)
    (hprune : ∀ t ∈ Finset.range 4, w t ≠ 0 →
      sa + oa t < da t ∨ sh + oh t < dh t) :
    ∑ t ∈ Finset.range 4, w t = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  by_contra hw
  have hsa : 3 ≤ sa := le_trans hmin (min_le_left sa sh)
  have hsh : 3 ≤ sh := le_trans hmin (min_le_right sa sh)
  rcases hprune t ht hw with h | h
  · have := hda t ht
    have := hoa t
    omega
  · have := hdh t ht
    have := hoh t
    omega

/-- Steps `t ≤ 2` (deadline increment `≤ 2`) already vanish at
`min sa sh ≥ 2`. -/
theorem exit0_steps_le_two_eq_zero_of_min_slack_ge_two
    (w : ℕ → ℝ) (sa sh : ℤ) (oa oh da dh : ℕ → ℤ)
    (hmin : 2 ≤ min sa sh)
    (hoa : ∀ t, 0 ≤ oa t) (hoh : ∀ t, 0 ≤ oh t)
    (hda : ∀ t ∈ Finset.range 3, da t ≤ 2)
    (hdh : ∀ t ∈ Finset.range 3, dh t ≤ 2)
    (hprune : ∀ t ∈ Finset.range 3, w t ≠ 0 →
      sa + oa t < da t ∨ sh + oh t < dh t) :
    ∑ t ∈ Finset.range 3, w t = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  by_contra hw
  have hsa : 2 ≤ sa := le_trans hmin (min_le_left sa sh)
  have hsh : 2 ≤ sh := le_trans hmin (min_le_right sa sh)
  rcases hprune t ht hw with h | h
  · have := hda t ht
    have := hoa t
    omega
  · have := hdh t ht
    have := hoh t
    omega

/-- `v = 0` case: if every term in the sum requires differ-count
`db t = 0` to be nonzero, and `v = 0` forces `db t ≥ 1` for all `t`
(root differs, descendants inherit), the sum is zero. -/
theorem exit0_eq_zero_of_v_eq_zero
    (w : ℕ → ℝ) (db : ℕ → ℕ) (s : Finset ℕ)
    (hdb : ∀ t ∈ s, 1 ≤ db t)
    (hprune : ∀ t ∈ s, w t ≠ 0 → db t = 0) :
    ∑ t ∈ s, w t = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  by_contra hw
  have h1 := hdb t ht
  have h0 := hprune t ht hw
  omega

/-- Combined support statement: exit0 vanishes if `v = 0` (via the
differ-count hypothesis) or if `min sa sh ≥ 3` (via pruning). -/
theorem exit0_support
    (w : ℕ → ℝ) (sa sh : ℤ) (oa oh da dh : ℕ → ℤ) (db : ℕ → ℕ)
    (hda : ∀ t ∈ Finset.range 4, da t ≤ 3)
    (hdh : ∀ t ∈ Finset.range 4, dh t ≤ 3)
    (hoa : ∀ t, 0 ≤ oa t) (hoh : ∀ t, 0 ≤ oh t)
    (hprune : ∀ t ∈ Finset.range 4, w t ≠ 0 →
      (sa + oa t < da t ∨ sh + oh t < dh t) ∧ db t = 0) :
    (∀ t ∈ Finset.range 4, 1 ≤ db t) ∨ 3 ≤ min sa sh →
    ∑ t ∈ Finset.range 4, w t = 0 := by
  rintro (hv | hmin)
  · exact exit0_eq_zero_of_v_eq_zero w db (Finset.range 4) hv
      (fun t ht hw => (hprune t ht hw).2)
  · exact exit0_eq_zero_of_min_slack_ge_three w sa sh oa oh da dh hmin
      hoa hoh hda hdh (fun t ht hw => (hprune t ht hw).1)

end Exit0SupportMu
