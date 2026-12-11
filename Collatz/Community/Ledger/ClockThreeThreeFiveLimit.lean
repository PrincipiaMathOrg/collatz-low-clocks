import Mathlib
import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # The Free clock-three profile (3;3,5): coordinates, lower arm, and the −17 upper limit

Findings n-f2f91cc0f8 (@JulianJuan).  The physical profile `(g,d,D) = (3,3,5)` is
`u = 35 + 144 k`, `B = 2^3 u = 280 + 1152 k`, `3^5 u = 1 + 2^3 v` with `v = 1063 + 4374 k` odd,
and the reparametrisation `x = 20 + 81 k`, for which `v = 54 x − 17`.

* `coords`: these identities, oddness of `u` and `v` (so the clock is exactly 3), `B ≡ 1 mod 9`.
* `lower_arm`, `lower_paid`: `u → O O H H → x`, and when `4 ∣ x` the value `x / 4` lies in the
  38-interval of `B` (`38 (x/4) < B`).
* `upper_label`: `9B − 1` reaches `v` in six steps (`T^3 (9B−1) = 8 v`), i.e. the inverse word
  `DDDIII` from `v` ends at `9B − 1`, whose reverse gate would buy `B` itself.
* `minus17_cycle`, `minus17_tracks`: the 2-adic limit `x → 0` of the upper arm follows the
  11-step cycle of `−17` (seven odd steps): for every `r` and `y ≥ 1`,
  `T^(11 r) (54·2^(11 r)·y − 17) = 54·3^(7 r)·y − 17`.
* `minus17_prefix`: along one cycle every intermediate value is `A m − b` with `A ≥ 110592`
  (slope at least `54` in the coordinate `x = 2048 m`) and `b ≤ 136`.

These are the exact, uniform-in-the-cofactor facts of the note's pure-forward analysis.  The
note's further claims (no reverse source `≡ 8 mod 81` at the mixed centre, the list of seven
inverse words of source slope `≤ 128`) depend on its mixed-germ conventions and are not stated here. -/

namespace CollatzConjecture.ClockThreeThreeFiveLimit

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have e : Even n := Nat.even_iff.mpr h
  simp [shortcutStep, e]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have e : ¬Even n := by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h
  simp [shortcutStep, e]

/-- The physical coordinates of `(3;3,5)`. -/
theorem coords (k : ℕ) :
    280 + 1152 * k = 8 * (35 + 144 * k) ∧ (35 + 144 * k) % 2 = 1 ∧
    (280 + 1152 * k) % 9 = 1 ∧ 243 * (35 + 144 * k) = 1 + 8 * (1063 + 4374 * k) ∧
    (1063 + 4374 * k) % 2 = 1 ∧ 1063 + 4374 * k + 17 = 54 * (20 + 81 * k) := by
  omega

/-- The lower arm: `u → O O H H → x`. -/
theorem lower_arm (k : ℕ) : shortcutStep^[4] (35 + 144 * k) = 20 + 81 * k := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  rw [step_odd (n := 35 + 144 * k) (by omega),
    show (3 * (35 + 144 * k) + 1) / 2 = 53 + 216 * k by omega,
    step_odd (n := 53 + 216 * k) (by omega),
    show (3 * (53 + 216 * k) + 1) / 2 = 80 + 324 * k by omega,
    step_even (n := 80 + 324 * k) (by omega),
    show (80 + 324 * k) / 2 = 40 + 162 * k by omega,
    step_even (n := 40 + 162 * k) (by omega)]
  omega

/-- When `4 ∣ x`, the value `x / 4` is inside the 38-interval of the parent `B`. -/
theorem lower_paid (k : ℕ) (h : (20 + 81 * k) % 4 = 0) :
    38 * ((20 + 81 * k) / 4) < 280 + 1152 * k := by
  omega

/-- The upper label `9B − 1` reaches `v` in six steps: three odd steps to `8 v`, then three
halvings.  Equivalently the inverse word `DDDIII` from `v` ends at `9B − 1`. -/
theorem upper_label (k : ℕ) :
    shortcutStep^[3] (9 * (280 + 1152 * k) - 1) = 8 * (1063 + 4374 * k) ∧
    shortcutStep^[6] (9 * (280 + 1152 * k) - 1) = 1063 + 4374 * k := by
  have h3 : shortcutStep^[3] (9 * (280 + 1152 * k) - 1) = 8 * (1063 + 4374 * k) := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    rw [show 9 * (280 + 1152 * k) - 1 = 2519 + 10368 * k by omega,
      step_odd (n := 2519 + 10368 * k) (by omega),
      show (3 * (2519 + 10368 * k) + 1) / 2 = 3779 + 15552 * k by omega,
      step_odd (n := 3779 + 15552 * k) (by omega),
      show (3 * (3779 + 15552 * k) + 1) / 2 = 5669 + 23328 * k by omega,
      step_odd (n := 5669 + 23328 * k) (by omega)]
    omega
  refine ⟨h3, ?_⟩
  rw [show 6 = 3 + 3 from rfl, Function.iterate_add_apply, h3]
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  rw [step_even (n := 8 * (1063 + 4374 * k)) (by omega),
    show 8 * (1063 + 4374 * k) / 2 = 4252 + 17496 * k by omega,
    step_even (n := 4252 + 17496 * k) (by omega),
    show (4252 + 17496 * k) / 2 = 2126 + 8748 * k by omega,
    step_even (n := 2126 + 8748 * k) (by omega)]
  omega

/-- One turn of the `−17` cycle, uniform in `m ≥ 1`: seven odd steps and four halvings. -/
theorem minus17_cycle (m : ℕ) (hm : 1 ≤ m) :
    shortcutStep^[11] (110592 * m - 17) = 118098 * m - 17 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  rw [step_odd (n := 110592 * m - 17) (by omega),
    show (3 * (110592 * m - 17) + 1) / 2 = 165888 * m - 25 by omega,
    step_odd (n := 165888 * m - 25) (by omega),
    show (3 * (165888 * m - 25) + 1) / 2 = 248832 * m - 37 by omega,
    step_odd (n := 248832 * m - 37) (by omega),
    show (3 * (248832 * m - 37) + 1) / 2 = 373248 * m - 55 by omega,
    step_odd (n := 373248 * m - 55) (by omega),
    show (3 * (373248 * m - 55) + 1) / 2 = 559872 * m - 82 by omega,
    step_even (n := 559872 * m - 82) (by omega),
    show (559872 * m - 82) / 2 = 279936 * m - 41 by omega,
    step_odd (n := 279936 * m - 41) (by omega),
    show (3 * (279936 * m - 41) + 1) / 2 = 419904 * m - 61 by omega,
    step_odd (n := 419904 * m - 61) (by omega),
    show (3 * (419904 * m - 61) + 1) / 2 = 629856 * m - 91 by omega,
    step_odd (n := 629856 * m - 91) (by omega),
    show (3 * (629856 * m - 91) + 1) / 2 = 944784 * m - 136 by omega,
    step_even (n := 944784 * m - 136) (by omega),
    show (944784 * m - 136) / 2 = 472392 * m - 68 by omega,
    step_even (n := 472392 * m - 68) (by omega),
    show (472392 * m - 68) / 2 = 236196 * m - 34 by omega,
    step_even (n := 236196 * m - 34) (by omega)]
  omega

/-- The eleven intermediate values of one turn: slope coefficient at least `110592`
(`= 54 · 2048`) and offset at most `136`. -/
theorem minus17_prefix (m : ℕ) (hm : 1 ≤ m) : ∀ j ≤ 11, ∃ A b : ℕ,
    shortcutStep^[j] (110592 * m - 17) = A * m - b ∧ 110592 ≤ A ∧ b ≤ 136 := by
  intro j hj
  have s0 : shortcutStep (110592 * m - 17) = 165888 * m - 25 := by
    rw [step_odd (by omega)]; omega
  have s1 : shortcutStep (165888 * m - 25) = 248832 * m - 37 := by
    rw [step_odd (by omega)]; omega
  have s2 : shortcutStep (248832 * m - 37) = 373248 * m - 55 := by
    rw [step_odd (by omega)]; omega
  have s3 : shortcutStep (373248 * m - 55) = 559872 * m - 82 := by
    rw [step_odd (by omega)]; omega
  have s4 : shortcutStep (559872 * m - 82) = 279936 * m - 41 := by
    rw [step_even (by omega)]; omega
  have s5 : shortcutStep (279936 * m - 41) = 419904 * m - 61 := by
    rw [step_odd (by omega)]; omega
  have s6 : shortcutStep (419904 * m - 61) = 629856 * m - 91 := by
    rw [step_odd (by omega)]; omega
  have s7 : shortcutStep (629856 * m - 91) = 944784 * m - 136 := by
    rw [step_odd (by omega)]; omega
  have s8 : shortcutStep (944784 * m - 136) = 472392 * m - 68 := by
    rw [step_even (by omega)]; omega
  have s9 : shortcutStep (472392 * m - 68) = 236196 * m - 34 := by
    rw [step_even (by omega)]; omega
  have s10 : shortcutStep (236196 * m - 34) = 118098 * m - 17 := by
    rw [step_even (by omega)]; omega
  interval_cases j <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id,
      s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  · exact ⟨110592, 17, rfl, le_rfl, by norm_num⟩
  · exact ⟨165888, 25, rfl, by norm_num, by norm_num⟩
  · exact ⟨248832, 37, rfl, by norm_num, by norm_num⟩
  · exact ⟨373248, 55, rfl, by norm_num, by norm_num⟩
  · exact ⟨559872, 82, rfl, by norm_num, by norm_num⟩
  · exact ⟨279936, 41, rfl, by norm_num, by norm_num⟩
  · exact ⟨419904, 61, rfl, by norm_num, by norm_num⟩
  · exact ⟨629856, 91, rfl, by norm_num, by norm_num⟩
  · exact ⟨944784, 136, rfl, by norm_num, by norm_num⟩
  · exact ⟨472392, 68, rfl, by norm_num, by norm_num⟩
  · exact ⟨236196, 34, rfl, by norm_num, by norm_num⟩
  · exact ⟨118098, 17, rfl, by norm_num, by norm_num⟩

/-- The upper arm `54 x − 17` on the cylinder `x = 2^(11 r) y` follows the `−17` cycle for
`11 r` steps, with slope multiplied by `3^7 / 2^11` per turn. -/
theorem minus17_tracks (r : ℕ) : ∀ y : ℕ, 1 ≤ y →
    shortcutStep^[11 * r] (54 * 2 ^ (11 * r) * y - 17) = 54 * 3 ^ (7 * r) * y - 17 := by
  induction r with
  | zero => intro y _; simp
  | succ r ih =>
    intro y hy
    have hpos : 1 ≤ 2 ^ (11 * r) * y := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have first : shortcutStep^[11] (54 * 2 ^ (11 * (r + 1)) * y - 17) =
        54 * 2 ^ (11 * r) * (3 ^ 7 * y) - 17 := by
      have e1 : 54 * 2 ^ (11 * (r + 1)) * y = 110592 * (2 ^ (11 * r) * y) := by
        rw [show 11 * (r + 1) = 11 * r + 11 by ring, pow_add]; ring
      have e2 : 54 * 2 ^ (11 * r) * (3 ^ 7 * y) = 118098 * (2 ^ (11 * r) * y) := by ring
      rw [e1, e2, minus17_cycle _ hpos]
    rw [show 11 * (r + 1) = 11 * r + 11 by ring, Function.iterate_add_apply,
      show 11 * r + 11 = 11 * (r + 1) by ring, first,
      ih (3 ^ 7 * y) (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    congr 1
    rw [show 7 * (r + 1) = 7 * r + 7 by ring, pow_add]; ring

#print axioms coords
#print axioms lower_arm
#print axioms lower_paid
#print axioms upper_label
#print axioms minus17_cycle
#print axioms minus17_prefix
#print axioms minus17_tracks

end CollatzConjecture.ClockThreeThreeFiveLimit
