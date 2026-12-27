import Mathlib

/- Alpha-avoidance height-only impossibility, second staged
slice (part lean-38b23be1b413), deepening the landed
AlphaAvoidCore remainder.

New here: the exact 3-adic level of a factorisation
`Q = j * 3 ^ t` with `3 ∤ j` is unique (two such
factorisations of the same `Q` have the same `t` and the
same `j`), the required level `417 * k / 1000` is
unbounded in `k` (so no fixed height-only bound `v3 <= B`
can supply it for all `k`, for any `B`), and the integer
form: any integer level `t` with `417 * k / 1000 <= t`
and `k >= 5` satisfies `t >= 3`, with `t` forced above
every fixed bound for large `k`.

NOT established here: ALPHA-AVOID itself, the 2-adic
identification of `beta = 1 / alpha'`, `Q0 = beta mod 2^m`,
`v3 (Q0) <= 2` for the actual `Q0`, the row-314 `Q(B)`
transfer, and any discharge of noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.AlphaAvoidSecondCore

/-- Exact level, restated for this slice: `3 ^ t ∣ j * 3 ^ t`
but `¬ 3 ^ (t + 1) ∣ j * 3 ^ t` when `3 ∤ j`. -/
theorem exact_level {j t : ℕ} (hj : ¬ 3 ∣ j) :
    3 ^ t ∣ j * 3 ^ t ∧ ¬ 3 ^ (t + 1) ∣ j * 3 ^ t := by
  constructor
  · exact Dvd.intro_left j rfl
  · rintro ⟨c, hc⟩
    apply hj
    have hpos : 0 < 3 ^ t := pow_pos (by norm_num) t
    have heq : j * 3 ^ t = (c * 3) * 3 ^ t := by
      rw [hc]; ring
    have hjc : j = c * 3 := Nat.mul_right_cancel hpos heq
    exact ⟨c, by rw [hjc]; ring⟩

/-- Level uniqueness: two factorisations of the same `Q`
with 3-free cofactors have equal levels and equal
cofactors, for all `j j' t t'`. -/
theorem level_unique {j j' t t' : ℕ} (hj : ¬ 3 ∣ j)
    (hj' : ¬ 3 ∣ j') (h : j * 3 ^ t = j' * 3 ^ t') :
    t = t' ∧ j = j' := by
  have ht : t ≤ t' := by
    by_contra hlt
    push_neg at hlt
    have h1 : 3 ^ (t' + 1) ∣ j' * 3 ^ t' := by
      rw [← h]
      exact dvd_trans (pow_dvd_pow 3 hlt)
        (Dvd.intro_left j rfl)
    exact (exact_level hj').2 h1
  have ht' : t' ≤ t := by
    by_contra hlt
    push_neg at hlt
    have h1 : 3 ^ (t + 1) ∣ j * 3 ^ t := by
      rw [h]
      exact dvd_trans (pow_dvd_pow 3 hlt)
        (Dvd.intro_left j' rfl)
    exact (exact_level hj).2 h1
  have hteq : t = t' := le_antisymm ht ht'
  refine ⟨hteq, ?_⟩
  rw [hteq] at h
  exact Nat.mul_right_cancel (pow_pos (by norm_num) t') h

/-- Required level is unbounded: for every bound `B`
there is `k` with `B < 417 * k / 1000`.  Hence no fixed
height-only bound can supply the required level for
all `k`. -/
theorem required_level_unbounded (B : ℝ) :
    ∃ k : ℕ, B < 417 * k / 1000 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1000 * B / 417)
  refine ⟨k, ?_⟩
  have hk' : 1000 * B / 417 < (k : ℝ) := hk
  have h417 : (0 : ℝ) < 417 := by norm_num
  rw [div_lt_iff₀ h417] at hk'
  linarith

/-- No fixed height-only bound `B` works for all `k`:
some `k >= 5` requires a level above `B`. -/
theorem no_fixed_height_bound (B : ℝ) :
    ∃ k : ℕ, 5 ≤ k ∧ B < 417 * k / 1000 := by
  obtain ⟨k, hk⟩ := required_level_unbounded (max B (417 * 5 / 1000))
  refine ⟨k, ?_, lt_of_le_of_lt (le_max_left _ _) hk⟩
  by_contra hlt
  push_neg at hlt
  have hk5 : (k : ℝ) < 5 := by exact_mod_cast hlt
  have h2 : 417 * (k : ℝ) / 1000 ≤ 417 * 5 / 1000 := by
    linarith
  have h3 : (417 : ℝ) * 5 / 1000 < 417 * k / 1000 :=
    lt_of_le_of_lt (le_max_right _ _) hk
  linarith

/-- Integer form: an integer level meeting the required
bound at `k >= 5` is at least `3`. -/
theorem integer_level_ge_three {k t : ℕ} (hk : 5 ≤ k)
    (ht : 417 * (k : ℝ) / 1000 ≤ t) : 3 ≤ t := by
  by_contra hlt
  push_neg at hlt
  have ht2 : (t : ℝ) ≤ 2 := by
    have : t ≤ 2 := by omega
    exact_mod_cast this
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- Gap form: the required level exceeds the height-only
supply `2` by an amount unbounded in `k`. -/
theorem gap_unbounded (B : ℝ) :
    ∃ k : ℕ, B < 417 * k / 1000 - 2 := by
  obtain ⟨k, hk⟩ := required_level_unbounded (B + 2)
  exact ⟨k, by linarith⟩

end CollatzConjecture.AlphaAvoidSecondCore
