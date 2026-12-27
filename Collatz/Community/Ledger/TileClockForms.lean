import Collatz.Community.Ledger.SurvivorResidues

/-!
# Exact clock forms of two height-one tracker tiles

For the tiles `(2,5)`: `B = 11026 + 18432 k` and `(2,15)`: `B = 6582034 + 18874368 k`, the first
`11` (resp. `21`) shortcut steps of both arms `B` and `9B - 1` follow a parity word that does not
depend on `k`, giving exact affine forms valid for every `k`, and the relation
`T^t (9B - 1) + 10 = 9 T^t B`. Proved from `SurvivorResidues.iter_exact`.
-/

namespace CollatzConjecture.TileClockForms

open CollatzConjecture.ParityWordCount CollatzConjecture.IntegerDropDensity
  CollatzConjecture.SurvivorResidues

theorem tile_2_5 (k : ℕ) :
    T^[11] (11026 + 18432 * k) = 3926 + 6561 * k ∧
      T^[11] (9 * (11026 + 18432 * k) - 1) = 35324 + 59049 * k := by
  have h1 := iter_exact 11 (9 * k) 11 11026 le_rfl
  have h2 := iter_exact 11 (81 * k) 11 99233 le_rfl
  have a1 : T^[11] 11026 = 3926 := by decide +kernel
  have a2 : oc 11 11026 = 6 := by decide +kernel
  have b1 : T^[11] 99233 = 35324 := by decide +kernel
  have b2 : oc 11 99233 = 6 := by decide +kernel
  rw [a1, a2] at h1
  rw [b1, b2] at h2
  constructor
  · rw [show 11026 + 18432 * k = 11026 + 2 ^ 11 * (9 * k) by ring, h1]; norm_num; ring
  · rw [show 9 * (11026 + 18432 * k) - 1 = 99233 + 2 ^ 11 * (81 * k) by omega, h2]; norm_num; ring

theorem tile_2_5_relation (k : ℕ) :
    T^[11] (9 * (11026 + 18432 * k) - 1) + 10 = 9 * T^[11] (11026 + 18432 * k) := by
  rw [(tile_2_5 k).1, (tile_2_5 k).2]; ring

theorem tile_2_15 (k : ℕ) :
    T^[21] (6582034 + 18874368 * k) = 185330 + 531441 * k ∧
      T^[21] (9 * (6582034 + 18874368 * k) - 1) = 1667960 + 4782969 * k := by
  have h1 := iter_exact 21 (9 * k) 21 6582034 le_rfl
  have h2 := iter_exact 21 (81 * k) 21 59238305 le_rfl
  have a1 : T^[21] 6582034 = 185330 := by decide +kernel
  have a2 : oc 21 6582034 = 10 := by decide +kernel
  have b1 : T^[21] 59238305 = 1667960 := by decide +kernel
  have b2 : oc 21 59238305 = 10 := by decide +kernel
  rw [a1, a2] at h1
  rw [b1, b2] at h2
  constructor
  · rw [show 6582034 + 18874368 * k = 6582034 + 2 ^ 21 * (9 * k) by ring, h1]; norm_num; ring
  · rw [show 9 * (6582034 + 18874368 * k) - 1 = 59238305 + 2 ^ 21 * (81 * k) by omega, h2]
    norm_num; ring

theorem tile_2_15_relation (k : ℕ) :
    T^[21] (9 * (6582034 + 18874368 * k) - 1) + 10 = 9 * T^[21] (6582034 + 18874368 * k) := by
  rw [(tile_2_15 k).1, (tile_2_15 k).2]; ring

theorem iter_one (j : ℕ) : T^[2 * j] 1 = 1 ∧ T^[2 * j + 1] 1 = 2 := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have e : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
    have h0 : T^[2 * (j + 1)] 1 = 1 := by
      rw [e, Function.iterate_succ_apply', ih.2]; rfl
    refine ⟨h0, ?_⟩
    rw [Function.iterate_succ_apply', h0]; rfl

/-- At `k = 0` the two arms of tile `(2,5)`, `11026` and `9 · 11026 - 1 = 99233`, are never equal
at the same clock: they reach `1` after `66` and `93` steps, an odd difference, and then
alternate `1, 2` out of phase. So no equal-clock meeting covers the whole tile. -/
theorem tile_2_5_no_equal_clock (i : ℕ) : T^[i] 11026 ≠ T^[i] 99233 := by
  by_cases hi : i < 93
  · have h : ∀ i < 93, T^[i] 11026 ≠ T^[i] 99233 := by decide +kernel
    exact h i hi
  · obtain ⟨d, rfl⟩ : ∃ d, i = d + 93 := ⟨i - 93, by omega⟩
    have hb : T^[66] 11026 = 1 := by decide +kernel
    have hu : T^[93] 99233 = 1 := by decide +kernel
    have L : T^[d + 93] 11026 = T^[d + 27] 1 := by
      rw [show d + 93 = (d + 27) + 66 by ring, Function.iterate_add_apply, hb]
    have R : T^[d + 93] 99233 = T^[d] 1 := by
      rw [Function.iterate_add_apply, hu]
    rw [L, R]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' d
    · rw [show 2 * j + 27 = 2 * (j + 13) + 1 by ring, (iter_one _).2, (iter_one _).1]; decide
    · rw [show 2 * j + 1 + 27 = 2 * (j + 14) by ring, (iter_one _).1, (iter_one _).2]; decide

/-! ## Variable clock on tile `(2,15)`: running out the 2-adic trap

Put `w = 185329 + 531441 t`, so the clock-21 arms are `1 + w` and `9w - 1`. If `w = 2^j u`,
then for `j` more steps the lower arm copies the cycle `1, 2` and the upper arm copies the fixed
point `-1`. At the `t`-dependent clock `21 + j` with `j = v₂(w)` the arms are exactly
`1 + 3^(j/2) u` (`j` even) or `2 + 3^((j+1)/2) u` (`j` odd), and `3^j · 9u - 1`. -/

theorem two_step_one (m : ℕ) : T^[2] (1 + 4 * m) = 1 + 3 * m := by
  show T (T (1 + 4 * m)) = 1 + 3 * m
  have h1 : T (1 + 4 * m) = 2 + 6 * m := by unfold T; rw [if_neg (by omega)]; omega
  rw [h1]; unfold T; rw [if_pos (by omega)]; omega

theorem iter_one_branch (i : ℕ) : ∀ u, T^[2 * i] (1 + 4 ^ i * u) = 1 + 3 ^ i * u := by
  induction i with
  | zero => intro u; simp
  | succ i ih =>
    intro u
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, Function.iterate_add_apply,
      show 4 ^ (i + 1) * u = 4 * (4 ^ i * u) by ring, two_step_one,
      show 3 * (4 ^ i * u) = 4 ^ i * (3 * u) by ring, ih]
    ring_nf

theorem iter_one_branch_odd (i u : ℕ) :
    T^[2 * i + 1] (1 + 2 * 4 ^ i * u) = 2 + 3 ^ (i + 1) * u := by
  rw [Function.iterate_succ_apply', show 2 * 4 ^ i * u = 4 ^ i * (2 * u) by ring, iter_one_branch,
    show 3 ^ i * (2 * u) = 2 * (3 ^ i * u) by ring, pow_succ,
    show 3 ^ i * 3 * u = 3 * (3 ^ i * u) by ring]
  generalize 3 ^ i * u = k
  unfold T; rw [if_neg (by omega)]; omega

theorem iter_minus_one (j : ℕ) : ∀ c, 1 ≤ c → T^[j] (2 ^ j * c - 1) = 3 ^ j * c - 1 := by
  induction j with
  | zero => intro c _; simp
  | succ j ih =>
    intro c hc
    rw [Function.iterate_succ_apply, show 2 ^ (j + 1) * c - 1 = 2 * (2 ^ j * c) - 1 by ring_nf]
    have hp : 1 ≤ 2 ^ j * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 : T (2 * (2 ^ j * c) - 1) = 2 ^ j * (3 * c) - 1 := by
      unfold T; rw [if_neg (by omega)]
      rw [show 2 ^ j * (3 * c) = 3 * (2 ^ j * c) by ring]; omega
    rw [h1, ih (3 * c) (by omega)]; ring_nf

/-- Variable clock, even case: if `185329 + 531441 t = 4^i u`, then after `21 + 2i` steps the arms
of `B = 6582034 + 18874368 t` are `1 + 3^i u` and `9^(i+1) u - 1`. -/
theorem tile_2_15_variable_even (t i u : ℕ) (hw : 185329 + 531441 * t = 4 ^ i * u) :
    T^[21 + 2 * i] (6582034 + 18874368 * t) = 1 + 3 ^ i * u ∧
      T^[21 + 2 * i] (9 * (6582034 + 18874368 * t) - 1) = 9 ^ (i + 1) * u - 1 := by
  have hu : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hw; simp at hw
    · exact h
  obtain ⟨h1, h2⟩ := tile_2_15 t
  constructor
  · rw [add_comm, Function.iterate_add_apply, h1,
      show 185330 + 531441 * t = 1 + 4 ^ i * u by omega, iter_one_branch]
  · rw [add_comm, Function.iterate_add_apply, h2,
      show 1667960 + 4782969 * t = 2 ^ (2 * i) * (9 * u) - 1 by
        rw [pow_mul]; norm_num
        rw [show 4 ^ i * (9 * u) = 9 * (4 ^ i * u) by ring, ← hw]; omega,
      iter_minus_one _ _ (by omega), pow_mul]
    norm_num; ring_nf

/-- Variable clock, odd case: if `185329 + 531441 t = 2 · 4^i u`, then after `22 + 2i` steps the
arms are `2 + 3^(i+1) u` and `3 · 9^(i+1) u - 1`. -/
theorem tile_2_15_variable_odd (t i u : ℕ) (hw : 185329 + 531441 * t = 2 * 4 ^ i * u) :
    T^[21 + (2 * i + 1)] (6582034 + 18874368 * t) = 2 + 3 ^ (i + 1) * u ∧
      T^[21 + (2 * i + 1)] (9 * (6582034 + 18874368 * t) - 1) = 3 * 9 ^ (i + 1) * u - 1 := by
  have hu : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hw; simp at hw
    · exact h
  obtain ⟨h1, h2⟩ := tile_2_15 t
  constructor
  · rw [add_comm, Function.iterate_add_apply, h1,
      show 185330 + 531441 * t = 1 + 2 * 4 ^ i * u by omega, iter_one_branch_odd]
  · rw [add_comm, Function.iterate_add_apply, h2,
      show 1667960 + 4782969 * t = 2 ^ (2 * i + 1) * (9 * u) - 1 by
        rw [pow_succ, pow_mul]; norm_num
        rw [show 4 ^ i * 2 * (9 * u) = 9 * (2 * 4 ^ i * u) by ring, ← hw]; omega,
      iter_minus_one _ _ (by omega), pow_succ, pow_mul]
    norm_num; ring_nf

end CollatzConjecture.TileClockForms
