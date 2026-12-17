import Collatz.Community.Ledger.TriplingReceiverUnionGraph

/-!
# Negative-cycle core jumps and decoupled basin bridge

`Row314CoreJump` (`x + 1 = 2^a * 3^e * w` -> `w`) attacks only the `-1` fixed point and is
blocked on the mod-81 `{-5, -7, -10}` cycle lock (`Row314CycleLockNoReroute`,
`Row314HeavyArmLock`) and the 11-cycle of `-17`.

This module supplies unbounded-clock, run-invariant **negative-cycle core jumps** over the
generic receiver graph `EqvGen (TriplingReceiverUnionGraph.Edge V B A)` (of which
`Row314FundedBasin.Path W B` is an instance), together with a generic decoupled-arm basin
bridge:

1. **Zero-landing `{-7, -10, -5}` core jump** (`c₀ = -2/3`):
   For `3 * c + 2 = 2^m * w` (`2 ≤ m`), `T^m c = w` and `9c - 1 = 3 * 2^m * w - 7` traces the
   entire `{-7, -10, -5}` cycle, joining `x` directly to `w` (pure `2^-m` contraction).
2. **Zero-landing `-5` core jump** (`c₀ = -19/27`):
   For `27 * c + 19 = 2^(a + 3r + 2) * w`, joins `x = 2^a * 3^(2r) * w - 5` directly to `w`
   (including `r = 0`, where `3 ∤ x + 5`).
3. **One-landing `-5` core jump (`c₀ = -8/9`) & 100% H1 upper-lock escape**:
   For `x + 5 = 2^a * 3^(2r) * w`, one edge `9 * c + 8 = 2^(a + 3r + 1) * w` sends the
   growing `(110)^n` lock onto the contracting `{1, 2}` orbit `1 + 3^k * 2^(a+3r-4-2k) * w`.
   On the H1 upper lock `B = 82 + 576q`, `940 + 6561q = 2^H * w`, the universal helper
   `c = 208 + 1458q` (`c % 9 = 1` for **every** `q`) satisfies `T^5(9c - 1) = T^10(9B - 1)`,
   escapes the upper lock into `{1, 2}`, and at `H = 12 + 2r` synchronizes with the lower arm
   as `(1 + 3^(r+4) w, 2 + 3^(r+5) w)` — putting 100% of the deep upper lock into any
   connected basin `[1, N]` from a single comparison edge.
4. **One-landing `-17`-cycle core jump** (`c₀ = -64/81`):
   For `x + 17 = 2^a * 3^(7r) * w`, one edge `81 * c + 64 = 2^(a + 11r + 2) * w` jumps out
   of the growing 11-cycle of `-17` directly onto `1 + 3^k * 2^(a+11r-10-2k) * w`.
5. **H1 lower-lock physically-smaller Row-314 escape (`c % 576 = 82`, `7 * c < B`)**:
   On `q = 168 + 243u` (`1/243` of the lower lock, `112 + 729q = 2^H * w`, `H ≥ 8`), the
   helper `c = 12754 + 18432u` satisfies `c % 576 = 82`, `7 * c < B`,
   `T^11(9c - 1) = T^6(B)`, and `T^(19+2k)(c) = 1 + 3^k * 2^(H-8-2k) * w`.
-/

namespace CollatzConjecture.Row314CycleCoreJump
open Function Relation
open TriplingReceiverUnionGraph (Edge Uniform uniform_iff_connected)

/-! ### 0. Generic graph and exact scaled shortcut step helpers -/

/-- Forward shortcut steps are edges of every receiver graph. -/
theorem orbit_path (V : ℕ → ℕ) (B : ℕ) (A : ℕ → Prop) (i x : ℕ) :
    EqvGen (Edge V B A) x (shortcutStep^[i] x) := by
  induction i generalizing x with
  | zero => exact EqvGen.refl x
  | succ i ih =>
    rw [iterate_succ_apply]
    exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inl rfl)) (ih _)

/-- Halving lemma: `T^m (2^m * t) = t`. -/
theorem halve (m t : ℕ) : shortcutStep^[m] (2 ^ m * t) = t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : shortcutStep (2 ^ (m + 1) * t) = 2 ^ m * t := by
      rw [pow_succ', Nat.mul_assoc, shortcutStep, ite_eq_left (even_two_mul _)]
      omega
    rw [iterate_succ_apply, h, ih]

private theorem pow_split {k m : ℕ} (h : k ≤ m) : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
  rw [← pow_add, Nat.add_sub_of_le h]

private theorem step_even {n k : ℕ} (h : n = 2 * k) : shortcutStep n = k := by
  rw [h, shortcutStep, ite_eq_left (even_two_mul k)]
  omega

private theorem step_odd {n k : ℕ} (h : n = 2 * k + 1) : shortcutStep n = 3 * k + 2 := by
  have odd : ¬Even n := by rw [Nat.even_iff]; omega
  rw [shortcutStep, ite_eq_right odd]
  omega

private theorem scaled_even {d n : ℕ} {rhs : ℤ} (hd : d % 2 = 1)
    (h : (d : ℤ) * n = 2 * rhs) : (d : ℤ) * shortcutStep n = rhs := by
  have hmod : ((d : ℤ) * n) % 2 = 0 := by rw [h]; omega
  rw [Int.mul_emod] at hmod
  have hdZ : (d : ℤ) % 2 = 1 := by exact_mod_cast hd
  have hn : n % 2 = 0 := by rw [hdZ] at hmod; omega
  have hs : shortcutStep n = n / 2 := by rw [shortcutStep, ite_eq_left (Nat.even_iff.mpr hn)]
  have h2 : (n : ℤ) = 2 * (n / 2 : ℕ) := by omega
  rw [hs]
  have hmul : 2 * ((d : ℤ) * (n / 2 : ℕ)) = 2 * rhs := by
    calc 2 * ((d : ℤ) * (n / 2 : ℕ)) = (d : ℤ) * (2 * (n / 2 : ℕ)) := by ring
      _ = (d : ℤ) * n := by rw [← h2]
      _ = 2 * rhs := h
  omega

private theorem scaled_odd {d n : ℕ} {rhs : ℤ} (hd : d % 2 = 1)
    (h : (d : ℤ) * n = rhs) (hodd : rhs % 2 = 1) :
    (d : ℤ) * shortcutStep n = (3 * rhs + d) / 2 := by
  have hmod : ((d : ℤ) * n) % 2 = 1 := by rw [h]; exact hodd
  rw [Int.mul_emod] at hmod
  have hdZ : (d : ℤ) % 2 = 1 := by exact_mod_cast hd
  have hn : n % 2 = 1 := by rw [hdZ] at hmod; omega
  have hs : shortcutStep n = (3 * n + 1) / 2 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
  have h2 : 2 * ((3 * n + 1) / 2 : ℕ) = 3 * n + 1 := by omega
  have h2Z : (2 : ℤ) * ((3 * n + 1) / 2 : ℕ) = 3 * n + 1 := by exact_mod_cast h2
  rw [hs]
  have hmul : 2 * ((d : ℤ) * ((3 * n + 1) / 2 : ℕ)) = 3 * rhs + d := by
    calc 2 * ((d : ℤ) * ((3 * n + 1) / 2 : ℕ))
        = (d : ℤ) * (2 * ((3 * n + 1) / 2 : ℕ)) := by ring
      _ = (d : ℤ) * (3 * n + 1) := by rw [h2Z]
      _ = 3 * ((d : ℤ) * n) + d := by ring
      _ = 3 * rhs + d := by rw [h]
  omega

private theorem iter_scaled_even {d k n : ℕ} {rhs : ℤ} (hd : d % 2 = 1)
    (h : (d : ℤ) * shortcutStep^[k] n = 2 * rhs) :
    (d : ℤ) * shortcutStep^[k + 1] n = rhs := by
  rw [iterate_succ_apply']
  exact scaled_even hd h

private theorem iter_even {d k k' n : ℕ} {rhs rhs' : ℤ} (hd : d % 2 = 1) (hk : k + 1 = k')
    (h : (d : ℤ) * shortcutStep^[k] n = rhs) (hr : rhs = 2 * rhs') :
    (d : ℤ) * shortcutStep^[k'] n = rhs' := by
  subst hk; rw [hr] at h; exact iter_scaled_even hd h

private theorem iter_odd_div3 {d0 d k k' n : ℕ} {rhs rhs' : ℤ}
    (hd0 : d0 = 3 * d) (hd : d % 2 = 1) (hk : k + 1 = k')
    (h : (d0 : ℤ) * shortcutStep^[k] n = rhs) (hr : 3 * rhs + d0 = 6 * rhs') :
    (d : ℤ) * shortcutStep^[k'] n = rhs' := by
  subst hk
  have hd0_odd : d0 % 2 = 1 := by omega
  have hodd : rhs % 2 = 1 := by omega
  have s : (d0 : ℤ) * shortcutStep^[k + 1] n = (3 * rhs + d0) / 2 := by
    rw [iterate_succ_apply']; exact scaled_odd hd0_odd h hodd
  have hdiv : (3 * rhs + (d0 : ℤ)) / 2 = 3 * rhs' := by omega
  have h3 : 3 * ((d : ℤ) * shortcutStep^[k + 1] n) = 3 * rhs' := by
    calc 3 * ((d : ℤ) * shortcutStep^[k + 1] n)
        = (d0 : ℤ) * shortcutStep^[k + 1] n := by rw [hd0]; push_cast; ring
      _ = (3 * rhs + d0) / 2 := s
      _ = 3 * rhs' := hdiv
  linarith

/-- Positive-cycle `{1, 2}` descent: `T^(2k) (4^k * t + 1) = 3^k * t + 1`. -/
theorem pos_cycle_descent (k t : ℕ) :
    shortcutStep^[2 * k] (4 ^ k * t + 1) = 3 ^ k * t + 1 := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have h1 : shortcutStep (4 ^ (k + 1) * t + 1) = 3 * (2 * (4 ^ k * t)) + 2 := by
      apply step_odd
      rw [pow_succ']
      ring
    have h2 : shortcutStep (3 * (2 * (4 ^ k * t)) + 2) = 4 ^ k * (3 * t) + 1 := by
      apply step_even
      ring
    have hstep2 : shortcutStep^[2] (4 ^ (k + 1) * t + 1) = 4 ^ k * (3 * t) + 1 := by
      change shortcutStep (shortcutStep (4 ^ (k + 1) * t + 1)) = _
      rw [h1, h2]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, iterate_add_apply, hstep2, ih (3 * t), pow_succ']
    ring

/-- Positive-cycle `{1, 2}` descent written with `2^(2k)`: `T^(2k) (2^(2k) * t + 1) = 3^k * t + 1`. -/
theorem pos_cycle_descent_two (k t : ℕ) :
    shortcutStep^[2 * k] (2 ^ (2 * k) * t + 1) = 3 ^ k * t + 1 := by
  rw [pow_mul]
  exact pos_cycle_descent k t

/-! ### Cycle ascent identities for `{-5, -7, -10}` and the 11-cycle of `-17` -/

private theorem neg5_step3 {u : ℕ} (hu : 0 < u) :
    shortcutStep^[3] (8 * u - 5) = 9 * u - 5 := by
  have h1 : shortcutStep (8 * u - 5) = 12 * u - 7 := by
    have := step_odd (n := 8 * u - 5) (k := 4 * u - 3) (by omega); omega
  have h2 : shortcutStep (12 * u - 7) = 18 * u - 10 := by
    have := step_odd (n := 12 * u - 7) (k := 6 * u - 4) (by omega); omega
  have h3 : shortcutStep (18 * u - 10) = 9 * u - 5 := by
    have := step_even (n := 18 * u - 10) (k := 9 * u - 5) (by omega); omega
  change shortcutStep (shortcutStep (shortcutStep (8 * u - 5))) = 9 * u - 5
  rw [h1, h2, h3]

/-- `{-5, -7, -10}` ascent from `-5`: `T^(3r) (2^(a + 3r) * w - 5) = 2^a * 3^(2r) * w - 5`. -/
theorem neg5_ascent (r a w : ℕ) (hw : 0 < w) :
    shortcutStep^[3 * r] (2 ^ (a + 3 * r) * w - 5) = 2 ^ a * 3 ^ (2 * r) * w - 5 := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    have hstep : 2 ^ (a + 3 * (r + 1)) * w - 5 = 8 * (2 ^ (a + 3 * r) * w) - 5 := by
      have : 2 ^ (a + 3 * (r + 1)) = 8 * 2 ^ (a + 3 * r) := by
        rw [show a + 3 * (r + 1) = (a + 3 * r) + 3 by omega, pow_add]; ring
      rw [this, Nat.mul_assoc]
    have hpos : 0 < 2 ^ (a + 3 * r) * w := by positivity
    have hsplit : shortcutStep^[3 * (r + 1)] (2 ^ (a + 3 * (r + 1)) * w - 5) =
        shortcutStep^[3 * r] (shortcutStep^[3] (2 ^ (a + 3 * (r + 1)) * w - 5)) := by
      conv_lhs => rw [show 3 * (r + 1) = 3 * r + 3 by omega]
      exact iterate_add_apply _ _ _ _
    rw [hsplit, hstep, neg5_step3 hpos]
    have hrew : 9 * (2 ^ (a + 3 * r) * w) = 2 ^ (a + 3 * r) * (9 * w) := by ring
    rw [hrew, ih (9 * w) (by positivity)]
    congr 1
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
    ring

private theorem neg7_step3 {u : ℕ} (hu : 0 < u) :
    shortcutStep^[3] (24 * u - 7) = 27 * u - 7 := by
  have h1 : shortcutStep (24 * u - 7) = 36 * u - 10 := by
    have := step_odd (n := 24 * u - 7) (k := 12 * u - 4) (by omega); omega
  have h2 : shortcutStep (36 * u - 10) = 18 * u - 5 := by
    have := step_even (n := 36 * u - 10) (k := 18 * u - 5) (by omega); omega
  have h3 : shortcutStep (18 * u - 5) = 27 * u - 7 := by
    have := step_odd (n := 18 * u - 5) (k := 9 * u - 3) (by omega); omega
  change shortcutStep (shortcutStep (shortcutStep (24 * u - 7))) = 27 * u - 7
  rw [h1, h2, h3]

/-- `{-5, -7, -10}` ascent from `-7`: `T^(3r) (3 * 2^(a + 3r) * w - 7) = 2^a * 3^(2r+1) * w - 7`. -/
theorem neg7_ascent (r a w : ℕ) (hw : 0 < w) :
    shortcutStep^[3 * r] (3 * 2 ^ (a + 3 * r) * w - 7) = 2 ^ a * 3 ^ (2 * r + 1) * w - 7 := by
  induction r generalizing w with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, iterate_zero, id_eq, Nat.zero_add, pow_one]
    congr 1; ring
  | succ r ih =>
    have hstep : 3 * 2 ^ (a + 3 * (r + 1)) * w - 7 = 24 * (2 ^ (a + 3 * r) * w) - 7 := by
      have : 2 ^ (a + 3 * (r + 1)) = 8 * 2 ^ (a + 3 * r) := by
        rw [show a + 3 * (r + 1) = (a + 3 * r) + 3 by omega, pow_add]; ring
      rw [this]; congr 1; ring
    have hpos : 0 < 2 ^ (a + 3 * r) * w := by positivity
    have hsplit : shortcutStep^[3 * (r + 1)] (3 * 2 ^ (a + 3 * (r + 1)) * w - 7) =
        shortcutStep^[3 * r] (shortcutStep^[3] (3 * 2 ^ (a + 3 * (r + 1)) * w - 7)) := by
      conv_lhs => rw [show 3 * (r + 1) = 3 * r + 3 by omega]
      exact iterate_add_apply _ _ _ _
    rw [hsplit, hstep, neg7_step3 hpos]
    have hrew : 27 * (2 ^ (a + 3 * r) * w) = 3 * 2 ^ (a + 3 * r) * (9 * w) := by ring
    rw [hrew, ih (9 * w) (by positivity)]
    congr 1
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]
    ring

private theorem neg17_step11 {u : ℕ} (hu : 0 < u) :
    shortcutStep^[11] (2048 * u - 17) = 2187 * u - 17 := by
  have h1 : shortcutStep (2048 * u - 17) = 3072 * u - 25 := by
    have := step_odd (n := 2048 * u - 17) (k := 1024 * u - 9) (by omega); omega
  have h2 : shortcutStep (3072 * u - 25) = 4608 * u - 37 := by
    have := step_odd (n := 3072 * u - 25) (k := 1536 * u - 13) (by omega); omega
  have h3 : shortcutStep (4608 * u - 37) = 6912 * u - 55 := by
    have := step_odd (n := 4608 * u - 37) (k := 2304 * u - 19) (by omega); omega
  have h4 : shortcutStep (6912 * u - 55) = 10368 * u - 82 := by
    have := step_odd (n := 6912 * u - 55) (k := 3456 * u - 28) (by omega); omega
  have h5 : shortcutStep (10368 * u - 82) = 5184 * u - 41 := by
    have := step_even (n := 10368 * u - 82) (k := 5184 * u - 41) (by omega); omega
  have h6 : shortcutStep (5184 * u - 41) = 7776 * u - 61 := by
    have := step_odd (n := 5184 * u - 41) (k := 2592 * u - 21) (by omega); omega
  have h7 : shortcutStep (7776 * u - 61) = 11664 * u - 91 := by
    have := step_odd (n := 7776 * u - 61) (k := 3888 * u - 31) (by omega); omega
  have h8 : shortcutStep (11664 * u - 91) = 17496 * u - 136 := by
    have := step_odd (n := 11664 * u - 91) (k := 5832 * u - 46) (by omega); omega
  have h9 : shortcutStep (17496 * u - 136) = 8748 * u - 68 := by
    have := step_even (n := 17496 * u - 136) (k := 8748 * u - 68) (by omega); omega
  have h10 : shortcutStep (8748 * u - 68) = 4374 * u - 34 := by
    have := step_even (n := 8748 * u - 68) (k := 4374 * u - 34) (by omega); omega
  have h11 : shortcutStep (4374 * u - 34) = 2187 * u - 17 := by
    have := step_even (n := 4374 * u - 34) (k := 2187 * u - 17) (by omega); omega
  rw [show (11 : ℕ) = 10 + 1 by rfl, iterate_add_apply, iterate_one, h1]
  rw [show (10 : ℕ) = 9 + 1 by rfl, iterate_add_apply, iterate_one, h2]
  rw [show (9 : ℕ) = 8 + 1 by rfl, iterate_add_apply, iterate_one, h3]
  rw [show (8 : ℕ) = 7 + 1 by rfl, iterate_add_apply, iterate_one, h4]
  rw [show (7 : ℕ) = 6 + 1 by rfl, iterate_add_apply, iterate_one, h5]
  rw [show (6 : ℕ) = 5 + 1 by rfl, iterate_add_apply, iterate_one, h6]
  rw [show (5 : ℕ) = 4 + 1 by rfl, iterate_add_apply, iterate_one, h7]
  rw [show (4 : ℕ) = 3 + 1 by rfl, iterate_add_apply, iterate_one, h8]
  rw [show (3 : ℕ) = 2 + 1 by rfl, iterate_add_apply, iterate_one, h9]
  rw [show (2 : ℕ) = 1 + 1 by rfl, iterate_add_apply, iterate_one, h10, h11]

/-- 11-cycle ascent from `-17`: `T^(11r) (2^(a + 11r) * w - 17) = 2^a * 3^(7r) * w - 17`. -/
theorem neg17_ascent (r a w : ℕ) (hw : 0 < w) :
    shortcutStep^[11 * r] (2 ^ (a + 11 * r) * w - 17) = 2 ^ a * 3 ^ (7 * r) * w - 17 := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    have hstep : 2 ^ (a + 11 * (r + 1)) * w - 17 = 2048 * (2 ^ (a + 11 * r) * w) - 17 := by
      have : 2 ^ (a + 11 * (r + 1)) = 2048 * 2 ^ (a + 11 * r) := by
        rw [show a + 11 * (r + 1) = (a + 11 * r) + 11 by omega, pow_add]; ring
      rw [this, Nat.mul_assoc]
    have hpos : 0 < 2 ^ (a + 11 * r) * w := by positivity
    have hsplit : shortcutStep^[11 * (r + 1)] (2 ^ (a + 11 * (r + 1)) * w - 17) =
        shortcutStep^[11 * r] (shortcutStep^[11] (2 ^ (a + 11 * (r + 1)) * w - 17)) := by
      conv_lhs => rw [show 11 * (r + 1) = 11 * r + 11 by omega]
      exact iterate_add_apply _ _ _ _
    rw [hsplit, hstep, neg17_step11 hpos]
    have hrew : 2187 * (2 ^ (a + 11 * r) * w) = 2 ^ (a + 11 * r) * (2187 * w) := by ring
    rw [hrew, ih (2187 * w) (by positivity)]
    congr 1
    rw [show 7 * (r + 1) = 7 * r + 7 by omega, pow_add]
    ring

/-! ### 1. Zero-landing `{-7, -10, -5}` core jump (`c₀ = -2/3`, pure `2^-m` contraction to `w`) -/

theorem neg7_zero_facts {c m w : ℕ} (hm : 2 ≤ m) (hc : 3 * c + 2 = 2 ^ m * w) :
    shortcutStep^[m] c = w ∧ 9 * c - 1 = 3 * 2 ^ m * w - 7 := by
  have hm2 : 2 ^ m * w = 4 * (2 ^ (m - 2) * w) := by
    rw [pow_split hm, Nat.mul_assoc]; norm_num
  have hz0 : (3 : ℤ) * c = 2 * (2 * (2 ^ (m - 2) * w : ℕ) - 1 : ℤ) := by omega
  have hz1 : (3 : ℤ) * shortcutStep c = 2 * (2 ^ (m - 2) * w : ℕ) - 1 :=
    scaled_even (by decide) hz0
  have hz2 : (3 : ℤ) * shortcutStep (shortcutStep c) =
      (3 * (2 * (2 ^ (m - 2) * w : ℕ) - 1) + 3) / 2 :=
    scaled_odd (by decide) hz1 (by omega)
  have ht2 : shortcutStep^[2] c = 2 ^ (m - 2) * w := by
    change shortcutStep (shortcutStep c) = 2 ^ (m - 2) * w; omega
  have hhi : 9 * c - 1 = 3 * 2 ^ m * w - 7 := by
    have hmul : 3 * (3 * c + 2) = 3 * (2 ^ m * w) := congrArg (3 * ·) hc
    have h3 : 3 * 2 ^ m * w = 3 * (2 ^ m * w) := by ring
    omega
  refine ⟨?_, hhi⟩
  have hmsplit : shortcutStep^[m] c = shortcutStep^[m - 2] (shortcutStep^[2] c) := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega]
    exact iterate_add_apply _ _ _ _
  rw [hmsplit, ht2, halve]

/-- One comparison `c = (2^(a+3r) w - 2)/3` jumps `x = 2^a 3^(2r+1) w - 7` directly to `w`. -/
theorem neg7_jump_path {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {x a r w c : ℕ}
    (wp : 0 < w) (hm : 2 ≤ a + 3 * r)
    (hx : x + 7 = 2 ^ a * 3 ^ (2 * r + 1) * w)
    (hc : 3 * c + 2 = 2 ^ (a + 3 * r) * w)
    (adm : A c) (cu : c % 9 = 1) (fee : V c < V B) :
    EqvGen (Edge V B A) x w := by
  have cp : 0 < c := by
    have : 4 ≤ 2 ^ (a + 3 * r) * w := by
      calc 4 = 2 ^ 2 * 1 := by norm_num
        _ ≤ 2 ^ (a + 3 * r) * w := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hm) wp
    omega
  obtain ⟨hlow, hhi⟩ := neg7_zero_facts hm hc
  have hreach : shortcutStep^[3 * r] (9 * c - 1) = x := by
    rw [hhi, neg7_ascent r a w wp]; omega
  have p_hi : EqvGen (Edge V B A) (9 * c - 1) x := by
    simpa only [hreach] using orbit_path V B A (3 * r) (9 * c - 1)
  have p_lo : EqvGen (Edge V B A) c w := by
    simpa only [hlow] using orbit_path V B A (a + 3 * r) c
  have edge : EqvGen (Edge V B A) c (9 * c - 1) :=
    EqvGen.rel _ _ (Or.inr ⟨adm, cp, cu, fee, rfl⟩)
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ p_hi)
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ edge) p_lo)

/-- One comparison `c = (2^(a+3r+1) w - 2)/3` jumps `x = 2^a 3^(2r+2) w - 10` directly to `w`. -/
theorem neg10_jump_path {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {x a r w c : ℕ}
    (wp : 0 < w) (hm : 2 ≤ a + 3 * r + 1)
    (hx : x + 10 = 2 ^ a * 3 ^ (2 * r + 2) * w)
    (hc : 3 * c + 2 = 2 ^ (a + 3 * r + 1) * w)
    (adm : A c) (cu : c % 9 = 1) (fee : V c < V B) :
    EqvGen (Edge V B A) x w := by
  have cp : 0 < c := by
    have : 4 ≤ 2 ^ (a + 3 * r + 1) * w := by
      calc 4 = 2 ^ 2 * 1 := by norm_num
        _ ≤ 2 ^ (a + 3 * r + 1) * w := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hm) wp
    omega
  obtain ⟨hlow, hhi⟩ := neg7_zero_facts hm hc
  have hstep1 : shortcutStep (2 ^ (a + 1) * 3 ^ (2 * r + 1) * w - 7) =
      2 ^ a * 3 ^ (2 * r + 2) * w - 10 := by
    have h2 : 2 ^ (a + 1) * 3 ^ (2 * r + 1) * w = 2 * (2 ^ a * 3 ^ (2 * r + 1) * w) := by
      rw [pow_succ']; ring
    have h3 : 2 ^ a * 3 ^ (2 * r + 2) * w = 3 * (2 ^ a * 3 ^ (2 * r + 1) * w) := by
      rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, pow_succ']; ring
    have hpos : 4 ≤ 2 ^ a * 3 ^ (2 * r + 1) * w := by
      have h3le : 3 ≤ 3 ^ (2 * r + 1) := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (2 * r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2le : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
      -- Wait: if a=0, r=0, w=1 then 2^a * 3^(2r+1) * w = 3, which gives a+3r+1 = 1 < 2 contradicting hm!
      by_cases ha : a = 0
      · subst ha
        have h3ge : 9 ≤ 3 ^ (2 * r + 1) := by
          have hr : 1 ≤ r := by omega
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ (2 * r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h9w := Nat.mul_le_mul h3ge wp
        simp only [Nat.mul_one] at h9w
        omega
      · have h2ge : 2 ≤ 2 ^ a := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        have hprod : 6 ≤ 2 ^ a * 3 ^ (2 * r + 1) := Nat.mul_le_mul h2ge h3le
        have := Nat.mul_le_mul hprod wp
        omega
    have := step_odd (n := 2 ^ (a + 1) * 3 ^ (2 * r + 1) * w - 7)
      (k := 2 ^ a * 3 ^ (2 * r + 1) * w - 4) (by omega)
    omega
  have hreach : shortcutStep^[3 * r + 1] (9 * c - 1) = x := by
    rw [show 3 * r + 1 = 1 + 3 * r by omega, iterate_add_apply, iterate_one, hhi,
      show a + 3 * r + 1 = (a + 1) + 3 * r by omega, neg7_ascent r (a + 1) w wp, hstep1]
    omega
  have p_hi : EqvGen (Edge V B A) (9 * c - 1) x := by
    simpa only [hreach] using orbit_path V B A (3 * r + 1) (9 * c - 1)
  have p_lo : EqvGen (Edge V B A) c w := by
    simpa only [hlow] using orbit_path V B A (a + 3 * r + 1) c
  have edge : EqvGen (Edge V B A) c (9 * c - 1) :=
    EqvGen.rel _ _ (Or.inr ⟨adm, cp, cu, fee, rfl⟩)
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ p_hi)
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ edge) p_lo)

/-- One comparison `c = (2^(a+3r+2) w - 2)/3` jumps `x = 2^a 3^(2r+2) w - 5` directly to `w`. -/
theorem neg5_of_neg7_jump_path {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {x a r w c : ℕ}
    (wp : 0 < w)
    (hx : x + 5 = 2 ^ a * 3 ^ (2 * r + 2) * w)
    (hc : 3 * c + 2 = 2 ^ (a + 3 * r + 2) * w)
    (adm : A c) (cu : c % 9 = 1) (fee : V c < V B) :
    EqvGen (Edge V B A) x w := by
  have hm : 2 ≤ a + 3 * r + 2 := by omega
  have cp : 0 < c := by
    have : 4 ≤ 2 ^ (a + 3 * r + 2) * w := by
      calc 4 = 2 ^ 2 * 1 := by norm_num
        _ ≤ 2 ^ (a + 3 * r + 2) * w := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hm) wp
    omega
  obtain ⟨hlow, hhi⟩ := neg7_zero_facts hm hc
  have hstep2 : shortcutStep^[2] (2 ^ (a + 2) * 3 ^ (2 * r + 1) * w - 7) =
      2 ^ a * 3 ^ (2 * r + 2) * w - 5 := by
    have h2 : 2 ^ (a + 2) * 3 ^ (2 * r + 1) * w = 4 * (2 ^ a * 3 ^ (2 * r + 1) * w) := by
      rw [pow_add]; ring
    have h3 : 2 ^ a * 3 ^ (2 * r + 2) * w = 3 * (2 ^ a * 3 ^ (2 * r + 1) * w) := by
      rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, pow_succ']; ring
    have hpos : 3 ≤ 2 ^ a * 3 ^ (2 * r + 1) * w := by
      have h3le : 3 ≤ 3 ^ (2 * r + 1) := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (2 * r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2le : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
      have h1 : 3 ≤ 2 ^ a * 3 ^ (2 * r + 1) := by
        calc 3 = 1 * 3 := by norm_num
          _ ≤ 2 ^ a * 3 ^ (2 * r + 1) := Nat.mul_le_mul h2le h3le
      calc 3 = 3 * 1 := by norm_num
        _ ≤ 2 ^ a * 3 ^ (2 * r + 1) * w := Nat.mul_le_mul h1 wp
    have s1 : shortcutStep (2 ^ (a + 2) * 3 ^ (2 * r + 1) * w - 7) =
        6 * (2 ^ a * 3 ^ (2 * r + 1) * w) - 10 := by
      have := step_odd (n := 2 ^ (a + 2) * 3 ^ (2 * r + 1) * w - 7)
        (k := 2 * (2 ^ a * 3 ^ (2 * r + 1) * w) - 4) (by omega)
      omega
    have s2 : shortcutStep (6 * (2 ^ a * 3 ^ (2 * r + 1) * w) - 10) =
        2 ^ a * 3 ^ (2 * r + 2) * w - 5 := by
      have := step_even (n := 6 * (2 ^ a * 3 ^ (2 * r + 1) * w) - 10)
        (k := 2 ^ a * 3 ^ (2 * r + 2) * w - 5) (by omega)
      omega
    change shortcutStep (shortcutStep _) = _
    rw [s1, s2]
  have hreach : shortcutStep^[3 * r + 2] (9 * c - 1) = x := by
    rw [show 3 * r + 2 = 2 + 3 * r by omega, iterate_add_apply, hhi,
      show a + 3 * r + 2 = (a + 2) + 3 * r by omega, neg7_ascent r (a + 2) w wp, hstep2]
    omega
  have p_hi : EqvGen (Edge V B A) (9 * c - 1) x := by
    simpa only [hreach] using orbit_path V B A (3 * r + 2) (9 * c - 1)
  have p_lo : EqvGen (Edge V B A) c w := by
    simpa only [hlow] using orbit_path V B A (a + 3 * r + 2) c
  have edge : EqvGen (Edge V B A) c (9 * c - 1) :=
    EqvGen.rel _ _ (Or.inr ⟨adm, cp, cu, fee, rfl⟩)
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ p_hi)
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ edge) p_lo)

/-! ### 2. Zero-landing `-5` core jump (`c₀ = -19/27`, handles `r = 0` / `3 ∤ x + 5` as well) -/

theorem neg5_zero_facts {c m w : ℕ} (hm : 3 ≤ m) (hc : 27 * c + 19 = 2 ^ m * w) :
    shortcutStep^[m] c = w ∧ shortcutStep^[2] (9 * c - 1) = 2 ^ (m - 2) * w - 5 := by
  have hm3 : 2 ^ m * w = 8 * (2 ^ (m - 3) * w) := by
    rw [pow_split hm, Nat.mul_assoc]; norm_num
  have hm2 : 2 ^ (m - 2) * w = 2 * (2 ^ (m - 3) * w) := by
    rw [pow_split (by omega : 1 ≤ m - 2), show m - 2 - 1 = m - 3 by omega, Nat.mul_assoc]
    norm_num
  set u := 2 ^ (m - 3) * w
  -- Lower arm: T^3 c = u = 2^(m-3) w
  have l0 : (27 : ℤ) * c = 8 * u - 19 := by omega
  have l1 : (9 : ℤ) * shortcutStep c = 4 * u - 5 := by
    have := scaled_odd (d := 27) (by decide) l0 (by omega); omega
  have l2 : (3 : ℤ) * shortcutStep (shortcutStep c) = 2 * u - 1 := by
    have := scaled_odd (d := 9) (by decide) l1 (by omega); omega
  have l3 : (1 : ℤ) * shortcutStep (shortcutStep (shortcutStep c)) = u := by
    have := scaled_odd (d := 3) (by decide) l2 (by omega); omega
  have ht3 : shortcutStep^[3] c = 2 ^ (m - 3) * w := by
    change shortcutStep (shortcutStep (shortcutStep c)) = u; omega
  -- Upper arm: 3*(9c - 1) = 8u - 22 => T^2(9c - 1) = 2u - 5
  have cp : 1 ≤ 9 * c := by
    have h2 : 2 ∣ 8 * u := ⟨4 * u, by ring⟩
    omega
  have u0 : (3 : ℤ) * (9 * c - 1 : ℕ) = 2 * (4 * u - 11 : ℤ) := by omega
  have u1 : (3 : ℤ) * shortcutStep (9 * c - 1) = 4 * u - 11 :=
    scaled_even (by decide) u0
  have u2 : (3 : ℤ) * shortcutStep (shortcutStep (9 * c - 1)) =
      (3 * (4 * u - 11 : ℤ) + 3) / 2 :=
    scaled_odd (by decide) u1 (by omega)
  have hu2 : shortcutStep^[2] (9 * c - 1) = 2 ^ (m - 2) * w - 5 := by
    change shortcutStep (shortcutStep (9 * c - 1)) = 2 ^ (m - 2) * w - 5; omega
  refine ⟨?_, hu2⟩
  have hmsplit : shortcutStep^[m] c = shortcutStep^[m - 3] (shortcutStep^[3] c) := by
    conv_lhs => rw [show m = (m - 3) + 3 by omega]
    exact iterate_add_apply _ _ _ _
  rw [hmsplit, ht3, halve]

/-- One comparison `c = (2^(a+3r+2) w - 19)/27` jumps `x = 2^a 3^(2r) w - 5` directly to `w`. -/
theorem neg5_zero_jump_path {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {x a r w c : ℕ}
    (wp : 0 < w) (har : 1 ≤ a + 3 * r)
    (hx : x + 5 = 2 ^ a * 3 ^ (2 * r) * w)
    (hc : 27 * c + 19 = 2 ^ (a + 3 * r + 2) * w)
    (adm : A c) (cu : c % 9 = 1) (fee : V c < V B) :
    EqvGen (Edge V B A) x w := by
  have hm : 3 ≤ a + 3 * r + 2 := by omega
  have cp : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0] at hc
    have h2 : 2 ∣ 2 ^ (a + 3 * r + 2) * w :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) w
    omega
  obtain ⟨hlow, hhi⟩ := neg5_zero_facts hm hc
  have hreach : shortcutStep^[3 * r + 2] (9 * c - 1) = x := by
    rw [iterate_add_apply, hhi, show a + 3 * r + 2 - 2 = a + 3 * r by omega,
      neg5_ascent r a w wp]; omega
  have p_hi : EqvGen (Edge V B A) (9 * c - 1) x := by
    simpa only [hreach] using orbit_path V B A (3 * r + 2) (9 * c - 1)
  have p_lo : EqvGen (Edge V B A) c w := by
    simpa only [hlow] using orbit_path V B A (a + 3 * r + 2) c
  have edge : EqvGen (Edge V B A) c (9 * c - 1) :=
    EqvGen.rel _ _ (Or.inr ⟨adm, cp, cu, fee, rfl⟩)
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ p_hi)
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ edge) p_lo)

/-! ### 3. One-landing `-5` core jump (`c₀ = -8/9`) and 100% H1 upper-lock escape -/

theorem neg5_one_facts {c m w : ℕ} (hw : 0 < w) (hm : 4 ≤ m)
    (hc : 9 * c + 8 = 2 ^ (m + 1) * w) :
    shortcutStep^[5] c = 2 ^ (m - 4) * w + 1 ∧
    shortcutStep^[5] (9 * c - 1) = 27 * (2 ^ (m - 4) * w) - 7 ∧
    shortcutStep^[4] (2 ^ m * w - 5) = 27 * (2 ^ (m - 4) * w) - 7 := by
  have hm4 : 2 ^ m * w = 16 * (2 ^ (m - 4) * w) := by
    rw [pow_split hm, Nat.mul_assoc]; norm_num
  have hm5 : 2 ^ (m + 1) * w = 32 * (2 ^ (m - 4) * w) := by
    rw [pow_succ', Nat.mul_assoc, hm4]; ring
  set u := 2 ^ (m - 4) * w
  have hu : 0 < u := by positivity
  -- Lower arm: 9c = 32u - 8 => T^5 c = u + 1
  have l0 : (9 : ℤ) * shortcutStep^[0] c = 32 * u - 8 := by
    simp only [iterate_zero, id_eq]; omega
  have l1 := iter_even (k' := 1) (rhs' := 16 * u - 4) (by decide) rfl l0 (by ring)
  have l2 := iter_even (k' := 2) (rhs' := 8 * u - 2) (by decide) rfl l1 (by ring)
  have l3 := iter_even (k' := 3) (rhs' := 4 * u - 1) (by decide) rfl l2 (by ring)
  have l4 := iter_odd_div3 (d := 3) (k' := 4) (rhs' := 2 * u + 1) rfl (by decide) rfl l3 (by ring)
  have l5 := iter_odd_div3 (d := 1) (k' := 5) (rhs' := u + 1) rfl (by decide) rfl l4 (by ring)
  -- Upper arm of c: 9c - 1 = 32u - 9 => T^5(9c - 1) = 27u - 7
  have u0 : 9 * c - 1 = 32 * u - 9 := by omega
  have u1 : shortcutStep (32 * u - 9) = 48 * u - 13 := by
    have := step_odd (n := 32 * u - 9) (k := 16 * u - 5) (by omega); omega
  have u2 : shortcutStep (48 * u - 13) = 72 * u - 19 := by
    have := step_odd (n := 48 * u - 13) (k := 24 * u - 7) (by omega); omega
  have u3 : shortcutStep (72 * u - 19) = 108 * u - 28 := by
    have := step_odd (n := 72 * u - 19) (k := 36 * u - 10) (by omega); omega
  have u4 : shortcutStep (108 * u - 28) = 54 * u - 14 := by
    have := step_even (n := 108 * u - 28) (k := 54 * u - 14) (by omega); omega
  have u5 : shortcutStep (54 * u - 14) = 27 * u - 7 := by
    have := step_even (n := 54 * u - 14) (k := 27 * u - 7) (by omega); omega
  -- Upper arm of x: 16u - 5 => T^4(16u - 5) = 27u - 7
  have x1 : shortcutStep (16 * u - 5) = 24 * u - 7 := by
    have := step_odd (n := 16 * u - 5) (k := 8 * u - 3) (by omega); omega
  have x2 : shortcutStep (24 * u - 7) = 36 * u - 10 := by
    have := step_odd (n := 24 * u - 7) (k := 12 * u - 4) (by omega); omega
  have x3 : shortcutStep (36 * u - 10) = 18 * u - 5 := by
    have := step_even (n := 36 * u - 10) (k := 18 * u - 5) (by omega); omega
  have x4 : shortcutStep (18 * u - 5) = 27 * u - 7 := by
    have := step_odd (n := 18 * u - 5) (k := 9 * u - 3) (by omega); omega
  refine ⟨by omega, ?_, ?_⟩
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (9 * c - 1))))) = _
    rw [u0, u1, u2, u3, u4, u5]
  · rw [hm4]
    change shortcutStep (shortcutStep (shortcutStep (shortcutStep (16 * u - 5)))) = _
    rw [x1, x2, x3, x4]

/-- One comparison `9c + 8 = 2^(a+3r+1) w` jumps `x = 2^a 3^(2r) w - 5` onto the contracting
    `{1, 2}` orbit `3^k * 2^(a+3r-4-2k) * w + 1`. -/
theorem neg5_one_jump_path {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {x a r w c k : ℕ}
    (wp : 0 < w) (hm : 4 ≤ a + 3 * r) (hk : 2 * k ≤ a + 3 * r - 4)
    (hx : x + 5 = 2 ^ a * 3 ^ (2 * r) * w)
    (hc : 9 * c + 8 = 2 ^ (a + 3 * r + 1) * w)
    (adm : A c) (cu : c % 9 = 1) (fee : V c < V B) :
    EqvGen (Edge V B A) x (3 ^ k * 2 ^ (a + 3 * r - 4 - 2 * k) * w + 1) := by
  have cp : 0 < c := by
    have : 32 ≤ 2 ^ (a + 3 * r + 1) * w := by
      calc 32 = 2 ^ 5 * 1 := by norm_num
        _ ≤ 2 ^ (a + 3 * r + 1) * w :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) wp
    omega
  obtain ⟨hl, hu, hx4⟩ := neg5_one_facts wp hm hc
  have hz_x : shortcutStep^[3 * r] (2 ^ (a + 3 * r) * w - 5) = x := by
    rw [neg5_ascent r a w wp]; omega
  have pz_x : EqvGen (Edge V B A) (2 ^ (a + 3 * r) * w - 5) x := by
    simpa only [hz_x] using orbit_path V B A (3 * r) (2 ^ (a + 3 * r) * w - 5)
  have pz_4 : EqvGen (Edge V B A) (2 ^ (a + 3 * r) * w - 5)
      (27 * (2 ^ (a + 3 * r - 4) * w) - 7) := by
    simpa only [hx4] using orbit_path V B A 4 (2 ^ (a + 3 * r) * w - 5)
  have pc_5 : EqvGen (Edge V B A) (9 * c - 1) (27 * (2 ^ (a + 3 * r - 4) * w) - 7) := by
    simpa only [hu] using orbit_path V B A 5 (9 * c - 1)
  have hc_lo : shortcutStep^[2 * k + 5] c = 3 ^ k * 2 ^ (a + 3 * r - 4 - 2 * k) * w + 1 := by
    rw [iterate_add_apply, hl]
    have hsplit : 2 ^ (a + 3 * r - 4) * w =
        2 ^ (2 * k) * (2 ^ (a + 3 * r - 4 - 2 * k) * w) := by
      rw [pow_split hk, Nat.mul_assoc]
    rw [hsplit, pos_cycle_descent_two, ← Nat.mul_assoc]
  have pc_lo : EqvGen (Edge V B A) c (3 ^ k * 2 ^ (a + 3 * r - 4 - 2 * k) * w + 1) := by
    simpa only [hc_lo] using orbit_path V B A (2 * k + 5) c
  have edge : EqvGen (Edge V B A) c (9 * c - 1) :=
    EqvGen.rel _ _ (Or.inr ⟨adm, cp, cu, fee, rfl⟩)
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ pz_x)
    (EqvGen.trans _ _ _ pz_4
      (EqvGen.trans _ _ _ (EqvGen.symm _ _ pc_5)
        (EqvGen.trans _ _ _ (EqvGen.symm _ _ edge) pc_lo)))

/-- Exact 6-step upper shift on H1: `T^6 (9*(82+576q) - 1) = 935 + 6561q`. -/
theorem h1_upper_shift6 (q : ℕ) :
    shortcutStep^[6] (9 * (82 + 576 * q) - 1) = 935 + 6561 * q := by
  have h1 : shortcutStep (9 * (82 + 576 * q) - 1) = 1106 + 7776 * q := by
    have := step_odd (n := 9 * (82 + 576 * q) - 1) (k := 368 + 2592 * q) (by omega); omega
  have h2 : shortcutStep (1106 + 7776 * q) = 553 + 3888 * q := by
    have := step_even (n := 1106 + 7776 * q) (k := 553 + 3888 * q) (by omega); omega
  have h3 : shortcutStep (553 + 3888 * q) = 830 + 5832 * q := by
    have := step_odd (n := 553 + 3888 * q) (k := 276 + 1944 * q) (by omega); omega
  have h4 : shortcutStep (830 + 5832 * q) = 415 + 2916 * q := by
    have := step_even (n := 830 + 5832 * q) (k := 415 + 2916 * q) (by omega); omega
  have h5 : shortcutStep (415 + 2916 * q) = 623 + 4374 * q := by
    have := step_odd (n := 415 + 2916 * q) (k := 207 + 1458 * q) (by omega); omega
  have h6 : shortcutStep (623 + 4374 * q) = 935 + 6561 * q := by
    have := step_odd (n := 623 + 4374 * q) (k := 311 + 2187 * q) (by omega); omega
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep _))))) = _
  rw [h1, h2, h3, h4, h5, h6]

/-- **100% H1 upper-lock escape:** for *every* `q` with `940 + 6561*q = 2^H * w` (`4 ≤ H`,
    `2*k ≤ H - 4`), the universal helper `c = 208 + 1458*q` (`c % 9 = 1` unconditionally)
    escapes the growing upper `(110)^n` lock onto `3^k * 2^(H - 4 - 2k) * w + 1`. -/
theorem h1_upper_lock_escape {V : ℕ → ℕ} {A : ℕ → Prop} {q H w k : ℕ}
    (hH : 4 ≤ H) (hk : 2 * k ≤ H - 4) (hlock : 940 + 6561 * q = 2 ^ H * w)
    (adm : A (208 + 1458 * q)) (fee : V (208 + 1458 * q) < V (82 + 576 * q)) :
    EqvGen (Edge V (82 + 576 * q) A) (9 * (82 + 576 * q) - 1)
      (3 ^ k * 2 ^ (H - 4 - 2 * k) * w + 1) := by
  have wp : 0 < w := Nat.pos_of_ne_zero (by intro hw; rw [hw, Nat.mul_zero] at hlock; omega)
  have hc : 9 * (208 + 1458 * q) + 8 = 2 ^ (H + 1) * w := by
    rw [pow_succ', Nat.mul_assoc, ← hlock]; ring
  have p6 : EqvGen (Edge V (82 + 576 * q) A) (9 * (82 + 576 * q) - 1) (935 + 6561 * q) := by
    simpa only [h1_upper_shift6 q] using orbit_path V (82 + 576 * q) A 6 (9 * (82 + 576 * q) - 1)
  have hx : 935 + 6561 * q + 5 = 2 ^ H * 3 ^ (2 * 0) * w := by
    simp only [Nat.mul_zero, pow_zero, Nat.mul_one]; omega
  have pjump := neg5_one_jump_path (V := V) (B := 82 + 576 * q) (A := A)
    (x := 935 + 6561 * q) (a := H) (r := 0) (w := w) (c := 208 + 1458 * q) (k := k)
    wp (by omega) (by omega) hx (by simpa using hc) adm (by omega) fee
  simpa using EqvGen.trans _ _ _ p6 pjump

/-- Exact 18-step lower-arm descent on the H1 upper lock:
    if `940 + 6561*q = 4096 * u`, then `T^18 (82 + 576*q) = 243 * u + 2`. -/
theorem h1_upper_lock_lower_arm18 {q u : ℕ} (h : 940 + 6561 * q = 4096 * u) :
    shortcutStep^[18] (82 + 576 * q) = 243 * u + 2 := by
  set B := 82 + 576 * q
  have e0 : (729 : ℤ) * shortcutStep^[0] B = 262144 * u - 382 := by
    simp only [iterate_zero, id_eq]
    have hB : (729 : ℤ) * (B : ℕ) = 64 * (940 + 6561 * q : ℕ) - 382 := by push_cast [B]; ring
    have hZ : (940 + 6561 * q : ℤ) = 4096 * u := by exact_mod_cast h
    omega
  have e1 := iter_even (k' := 1) (rhs' := 131072 * u - 191) (by decide) rfl e0 (by ring)
  have e2 := iter_odd_div3 (d := 243) (k' := 2) (rhs' := 65536 * u + 26) rfl (by decide) rfl e1 (by ring)
  have e3 := iter_even (k' := 3) (rhs' := 32768 * u + 13) (by decide) rfl e2 (by ring)
  have e4 := iter_odd_div3 (d := 81) (k' := 4) (rhs' := 16384 * u + 47) rfl (by decide) rfl e3 (by ring)
  have e5 := iter_odd_div3 (d := 27) (k' := 5) (rhs' := 8192 * u + 37) rfl (by decide) rfl e4 (by ring)
  have e6 := iter_odd_div3 (d := 9) (k' := 6) (rhs' := 4096 * u + 23) rfl (by decide) rfl e5 (by ring)
  have e7 := iter_odd_div3 (d := 3) (k' := 7) (rhs' := 2048 * u + 13) rfl (by decide) rfl e6 (by ring)
  have e8Z := iter_odd_div3 (d := 1) (k' := 8) (rhs' := 1024 * u + 7) rfl (by decide) rfl e7 (by ring)
  have e8 : shortcutStep^[8] B = 1024 * u + 7 := by omega
  clear e0 e1 e2 e3 e4 e5 e6 e7 e8Z h
  have t9  : shortcutStep (1024 * u + 7)  = 1536 * u + 11 := by
    rw [step_odd (k := 512 * u + 3) (by ring)]; ring
  have t10 : shortcutStep (1536 * u + 11) = 2304 * u + 17 := by
    rw [step_odd (k := 768 * u + 5) (by ring)]; ring
  have t11 : shortcutStep (2304 * u + 17) = 3456 * u + 26 := by
    rw [step_odd (k := 1152 * u + 8) (by ring)]; ring
  have t12 : shortcutStep (3456 * u + 26) = 1728 * u + 13 := step_even (by ring)
  have t13 : shortcutStep (1728 * u + 13) = 2592 * u + 20 := by
    rw [step_odd (k := 864 * u + 6) (by ring)]; ring
  have t14 : shortcutStep (2592 * u + 20) = 1296 * u + 10 := step_even (by ring)
  have t15 : shortcutStep (1296 * u + 10) = 648 * u + 5 := step_even (by ring)
  have t16 : shortcutStep (648 * u + 5)   = 972 * u + 8 := by
    rw [step_odd (k := 324 * u + 2) (by ring)]; ring
  have t17 : shortcutStep (972 * u + 8)   = 486 * u + 4 := step_even (by ring)
  have t18 : shortcutStep (486 * u + 4)   = 243 * u + 2 := step_even (by ring)
  rw [show (18 : ℕ) = 10 + 8 by rfl, iterate_add_apply, e8]
  rw [show (10 : ℕ) = 9 + 1 by rfl, iterate_add_apply, iterate_one, t9]
  rw [show (9 : ℕ) = 8 + 1 by rfl, iterate_add_apply, iterate_one, t10]
  rw [show (8 : ℕ) = 7 + 1 by rfl, iterate_add_apply, iterate_one, t11]
  rw [show (7 : ℕ) = 6 + 1 by rfl, iterate_add_apply, iterate_one, t12]
  rw [show (6 : ℕ) = 5 + 1 by rfl, iterate_add_apply, iterate_one, t13]
  rw [show (5 : ℕ) = 4 + 1 by rfl, iterate_add_apply, iterate_one, t14]
  rw [show (4 : ℕ) = 3 + 1 by rfl, iterate_add_apply, iterate_one, t15]
  rw [show (3 : ℕ) = 2 + 1 by rfl, iterate_add_apply, iterate_one, t16]
  rw [show (2 : ℕ) = 1 + 1 by rfl, iterate_add_apply, iterate_one, t17, t18]

/-- **Simultaneous H1 upper-lock synchronization (`(1 + q₁, 2 + 3 q₁)`):**
    at any even depth `H = 12 + 2r`, `940 + 6561*q = 2^(12 + 2r) * w`, the lower arm reaches
    `2 + 3^(r+5) * w` in `18 + 2r` steps (zero helpers), while ONE edge `c = 208 + 1458*q`
    connects the upper arm `9B - 1` to `1 + 3^(r+4) * w`. -/
theorem h1_upper_lock_pair_sync {V : ℕ → ℕ} {A : ℕ → Prop} {q r w : ℕ}
    (hlock : 940 + 6561 * q = 2 ^ (12 + 2 * r) * w)
    (adm : A (208 + 1458 * q)) (fee : V (208 + 1458 * q) < V (82 + 576 * q)) :
    shortcutStep^[18 + 2 * r] (82 + 576 * q) = 3 ^ (r + 5) * w + 2 ∧
    EqvGen (Edge V (82 + 576 * q) A) (9 * (82 + 576 * q) - 1) (3 ^ (r + 4) * w + 1) := by
  have hu : 940 + 6561 * q = 4096 * (2 ^ (2 * r) * w) := by
    rw [hlock, pow_add, Nat.mul_assoc]; norm_num
  have hlo18 := h1_upper_lock_lower_arm18 hu
  have hpos2 : ∀ k t, shortcutStep^[2 * k] (2 ^ (2 * k) * t + 2) = 3 ^ k * t + 2 := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      have s1 : shortcutStep (2 ^ (2 * (k + 1)) * t + 2) = 2 * (2 ^ (2 * k) * t) + 1 := by
        apply step_even
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      have s2 : shortcutStep (2 * (2 ^ (2 * k) * t) + 1) = 2 ^ (2 * k) * (3 * t) + 2 := by
        have := step_odd (n := 2 * (2 ^ (2 * k) * t) + 1) (k := 2 ^ (2 * k) * t) rfl
        rw [this]; ring
      have hstep2 : shortcutStep^[2] (2 ^ (2 * (k + 1)) * t + 2) = 2 ^ (2 * k) * (3 * t) + 2 := by
        change shortcutStep (shortcutStep _) = _; rw [s1, s2]
      have hsplit : shortcutStep^[2 * (k + 1)] (2 ^ (2 * (k + 1)) * t + 2) =
          shortcutStep^[2 * k] (shortcutStep^[2] (2 ^ (2 * (k + 1)) * t + 2)) := by
        conv_lhs => rw [show 2 * (k + 1) = 2 * k + 2 by omega]
        exact iterate_add_apply _ _ _ _
      rw [hsplit, hstep2, ih (3 * t), pow_succ']; ring
  refine ⟨?_, ?_⟩
  · rw [show 18 + 2 * r = 2 * r + 18 by omega, iterate_add_apply, hlo18,
      show 243 * (2 ^ (2 * r) * w) + 2 = 2 ^ (2 * r) * (243 * w) + 2 by ring, hpos2 r (243 * w),
      pow_add]
    ring
  · have hesc := h1_upper_lock_escape (V := V) (A := A) (q := q) (H := 12 + 2 * r) (w := w)
      (k := r + 4) (by omega) (by omega) hlock adm fee
    simpa [show 12 + 2 * r - 4 - 2 * (r + 4) = 0 by omega] using hesc

/-! ### 4. One-landing `-17`-cycle core jump (`c₀ = -64/81`) -/

theorem neg17_one_facts {c m w : ℕ} (hm : 12 ≤ m) (hc : 81 * c + 64 = 2 ^ m * w) :
    shortcutStep^[12] c = 2 ^ (m - 12) * w + 1 ∧
    shortcutStep^[2] (9 * c - 1) = 2 ^ (m - 2) * w - 17 := by
  have hm12 : 2 ^ m * w = 4096 * (2 ^ (m - 12) * w) := by
    rw [pow_split hm, Nat.mul_assoc]; norm_num
  have hm2 : 2 ^ (m - 2) * w = 1024 * (2 ^ (m - 12) * w) := by
    rw [pow_split (by omega : 10 ≤ m - 2), show m - 2 - 10 = m - 12 by omega, Nat.mul_assoc]
    norm_num
  set u := 2 ^ (m - 12) * w
  -- Lower arm: 81 c = 4096 u - 64 => T^12 c = u + 1
  have l0 : (81 : ℤ) * shortcutStep^[0] c = 4096 * u - 64 := by
    simp only [iterate_zero, id_eq]; omega
  have l1 := iter_even (k' := 1) (rhs' := 2048 * u - 32) (by decide) rfl l0 (by ring)
  have l2 := iter_even (k' := 2) (rhs' := 1024 * u - 16) (by decide) rfl l1 (by ring)
  have l3 := iter_even (k' := 3) (rhs' := 512 * u - 8) (by decide) rfl l2 (by ring)
  have l4 := iter_even (k' := 4) (rhs' := 256 * u - 4) (by decide) rfl l3 (by ring)
  have l5 := iter_even (k' := 5) (rhs' := 128 * u - 2) (by decide) rfl l4 (by ring)
  have l6 := iter_even (k' := 6) (rhs' := 64 * u - 1) (by decide) rfl l5 (by ring)
  have l7 := iter_odd_div3 (d := 27) (k' := 7) (rhs' := 32 * u + 13) rfl (by decide) rfl l6 (by ring)
  have l8 := iter_odd_div3 (d := 9) (k' := 8) (rhs' := 16 * u + 11) rfl (by decide) rfl l7 (by ring)
  have l9 := iter_odd_div3 (d := 3) (k' := 9) (rhs' := 8 * u + 7) rfl (by decide) rfl l8 (by ring)
  have l10Z := iter_odd_div3 (d := 1) (k' := 10) (rhs' := 4 * u + 4) rfl (by decide) rfl l9 (by ring)
  have l10 : shortcutStep^[10] c = 4 * u + 4 := by omega
  have l11 : shortcutStep (4 * u + 4) = 2 * u + 2 := step_even (by omega)
  have l12 : shortcutStep (2 * u + 2) = u + 1 := step_even (by omega)
  have hlow : shortcutStep^[12] c = u + 1 := by
    rw [show (12 : ℕ) = 2 + 10 by rfl, iterate_add_apply, l10]
    change shortcutStep (shortcutStep (4 * u + 4)) = u + 1
    rw [l11, l12]
  -- Upper arm: 9*(9c - 1) = 4096 u - 73 => T^2(9c - 1) = 1024 u - 17
  have cp : 1 ≤ 9 * c := by omega
  have u0 : (9 : ℤ) * (9 * c - 1 : ℕ) = 4096 * u - 73 := by omega
  have u1 : (3 : ℤ) * shortcutStep (9 * c - 1) = 2048 * u - 35 := by
    have := scaled_odd (d := 9) (by decide) u0 (by omega); omega
  have u2 : (1 : ℤ) * shortcutStep (shortcutStep (9 * c - 1)) = 1024 * u - 17 := by
    have := scaled_odd (d := 3) (by decide) u1 (by omega); omega
  have hhi : shortcutStep^[2] (9 * c - 1) = 2 ^ (m - 2) * w - 17 := by
    change shortcutStep (shortcutStep (9 * c - 1)) = 2 ^ (m - 2) * w - 17; omega
  exact ⟨hlow, hhi⟩

/-- One comparison `81c + 64 = 2^(a+11r+2) w` jumps `x = 2^a 3^(7r) w - 17` out of the
    growing 11-cycle of `-17` onto `3^k * 2^(a+11r-10-2k) * w + 1`. -/
theorem neg17_one_jump_path {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {x a r w c k : ℕ}
    (wp : 0 < w) (hm : 10 ≤ a + 11 * r) (hk : 2 * k ≤ a + 11 * r - 10)
    (hx : x + 17 = 2 ^ a * 3 ^ (7 * r) * w)
    (hc : 81 * c + 64 = 2 ^ (a + 11 * r + 2) * w)
    (adm : A c) (cu : c % 9 = 1) (fee : V c < V B) :
    EqvGen (Edge V B A) x (3 ^ k * 2 ^ (a + 11 * r - 10 - 2 * k) * w + 1) := by
  have cp : 0 < c := by
    have : 4096 ≤ 2 ^ (a + 11 * r + 2) * w := by
      calc 4096 = 2 ^ 12 * 1 := by norm_num
        _ ≤ 2 ^ (a + 11 * r + 2) * w :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) wp
    omega
  obtain ⟨hl, hu⟩ := neg17_one_facts (by omega : 12 ≤ a + 11 * r + 2) hc
  have hreach : shortcutStep^[11 * r + 2] (9 * c - 1) = x := by
    rw [iterate_add_apply, hu, show a + 11 * r + 2 - 2 = a + 11 * r by omega,
      neg17_ascent r a w wp]; omega
  have p_hi : EqvGen (Edge V B A) (9 * c - 1) x := by
    simpa only [hreach] using orbit_path V B A (11 * r + 2) (9 * c - 1)
  have hc_lo : shortcutStep^[2 * k + 12] c = 3 ^ k * 2 ^ (a + 11 * r - 10 - 2 * k) * w + 1 := by
    rw [iterate_add_apply, hl, show a + 11 * r + 2 - 12 = a + 11 * r - 10 by omega]
    have hsplit : 2 ^ (a + 11 * r - 10) * w =
        2 ^ (2 * k) * (2 ^ (a + 11 * r - 10 - 2 * k) * w) := by
      rw [pow_split hk, Nat.mul_assoc]
    rw [hsplit, pos_cycle_descent_two, ← Nat.mul_assoc]
  have p_lo : EqvGen (Edge V B A) c (3 ^ k * 2 ^ (a + 11 * r - 10 - 2 * k) * w + 1) := by
    simpa only [hc_lo] using orbit_path V B A (2 * k + 12) c
  have edge : EqvGen (Edge V B A) c (9 * c - 1) :=
    EqvGen.rel _ _ (Or.inr ⟨adm, cp, cu, fee, rfl⟩)
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ p_hi)
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ edge) p_lo)

/-! ### 5. H1 lower-lock physically-smaller Row-314 helper (`c % 576 = 82`, `7 * c < B`) -/

/-- Exact 6-step lower shift on H1: `T^6 (82 + 576*q) = 107 + 729*q`. -/
theorem h1_lower_shift6 (q : ℕ) :
    shortcutStep^[6] (82 + 576 * q) = 107 + 729 * q := by
  have h1 : shortcutStep (82 + 576 * q) = 41 + 288 * q := step_even (by omega)
  have h2 : shortcutStep (41 + 288 * q) = 62 + 432 * q := by
    have := step_odd (n := 41 + 288 * q) (k := 20 + 144 * q) (by omega); omega
  have h3 : shortcutStep (62 + 432 * q) = 31 + 216 * q := step_even (by omega)
  have h4 : shortcutStep (31 + 216 * q) = 47 + 324 * q := by
    have := step_odd (n := 31 + 216 * q) (k := 15 + 108 * q) (by omega); omega
  have h5 : shortcutStep (47 + 324 * q) = 71 + 486 * q := by
    have := step_odd (n := 47 + 324 * q) (k := 23 + 162 * q) (by omega); omega
  have h6 : shortcutStep (71 + 486 * q) = 107 + 729 * q := by
    have := step_odd (n := 71 + 486 * q) (k := 35 + 243 * q) (by omega); omega
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep _))))) = _
  rw [h1, h2, h3, h4, h5, h6]

/-- On `q = 168 + 243*u` with `112 + 729*q = 256*v`, the Row-314 helper `c = 12754 + 18432*u`
    satisfies `c % 576 = 82`, `7*c < B`, `T^11(9c - 1) = T^6(B)`, and `T^19(c) = v + 1`. -/
theorem h1_lower_row314_facts {u v : ℕ} (h : 112 + 729 * (168 + 243 * u) = 256 * v) :
    let c := 12754 + 18432 * u
    let B := 82 + 576 * (168 + 243 * u)
    c % 576 = 82 ∧ 7 * c < B ∧
    shortcutStep^[11] (9 * c - 1) = shortcutStep^[6] B ∧
    shortcutStep^[19] c = v + 1 := by
  dsimp only
  set c := 12754 + 18432 * u
  set B := 82 + 576 * (168 + 243 * u)
  have hrel : (19683 : ℤ) * c = 524288 * v - 15050 := by
    have hZ : (112 + 729 * (168 + 243 * u) : ℤ) = 256 * v := by exact_mod_cast h
    have hcZ : (c : ℤ) = 12754 + 18432 * u := by push_cast [c]; ring
    omega
  -- Upper 11 steps: 2187 * (9c - 1) = 524288 * v - 17237 => T^11(9c-1) = 256*v - 5
  have u0 : (2187 : ℤ) * shortcutStep^[0] (9 * c - 1) = 524288 * v - 17237 := by
    simp only [iterate_zero, id_eq]; omega
  have u1 := iter_odd_div3 (d := 729) (k' := 1) (rhs' := 262144 * v - 8254) rfl (by decide) rfl u0 (by ring)
  have u2 := iter_even (k' := 2) (rhs' := 131072 * v - 4127) (by decide) rfl u1 (by ring)
  have u3 := iter_odd_div3 (d := 243) (k' := 3) (rhs' := 65536 * v - 1942) rfl (by decide) rfl u2 (by ring)
  have u4 := iter_even (k' := 4) (rhs' := 32768 * v - 971) (by decide) rfl u3 (by ring)
  have u5 := iter_odd_div3 (d := 81) (k' := 5) (rhs' := 16384 * v - 445) rfl (by decide) rfl u4 (by ring)
  have u6 := iter_odd_div3 (d := 27) (k' := 6) (rhs' := 8192 * v - 209) rfl (by decide) rfl u5 (by ring)
  have u7 := iter_odd_div3 (d := 9) (k' := 7) (rhs' := 4096 * v - 100) rfl (by decide) rfl u6 (by ring)
  have u8 := iter_even (k' := 8) (rhs' := 2048 * v - 50) (by decide) rfl u7 (by ring)
  have u9 := iter_even (k' := 9) (rhs' := 1024 * v - 25) (by decide) rfl u8 (by ring)
  have u10 := iter_odd_div3 (d := 3) (k' := 10) (rhs' := 512 * v - 11) rfl (by decide) rfl u9 (by ring)
  have u11Z := iter_odd_div3 (d := 1) (k' := 11) (rhs' := 256 * v - 5) rfl (by decide) rfl u10 (by ring)
  have u11 : shortcutStep^[11] (9 * c - 1) = 256 * v - 5 := by
    have hvpos : 1 ≤ v := by omega
    omega
  clear u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11Z
  -- Lower 19 steps: T^19 c = v + 1
  have l0 : (19683 : ℤ) * shortcutStep^[0] c = 524288 * v - 15050 := by
    simp only [iterate_zero, id_eq]; exact hrel
  have l1 := iter_even (k' := 1) (rhs' := 262144 * v - 7525) (by decide) rfl l0 (by ring)
  have l2 := iter_odd_div3 (d := 6561) (k' := 2) (rhs' := 131072 * v - 482) rfl (by decide) rfl l1 (by ring)
  have l3 := iter_even (k' := 3) (rhs' := 65536 * v - 241) (by decide) rfl l2 (by ring)
  have l4 := iter_odd_div3 (d := 2187) (k' := 4) (rhs' := 32768 * v + 973) rfl (by decide) rfl l3 (by ring)
  have l5 := iter_odd_div3 (d := 729) (k' := 5) (rhs' := 16384 * v + 851) rfl (by decide) rfl l4 (by ring)
  have l6 := iter_odd_div3 (d := 243) (k' := 6) (rhs' := 8192 * v + 547) rfl (by decide) rfl l5 (by ring)
  have l7 := iter_odd_div3 (d := 81) (k' := 7) (rhs' := 4096 * v + 314) rfl (by decide) rfl l6 (by ring)
  have l8 := iter_even (k' := 8) (rhs' := 2048 * v + 157) (by decide) rfl l7 (by ring)
  have l9 := iter_odd_div3 (d := 27) (k' := 9) (rhs' := 1024 * v + 92) rfl (by decide) rfl l8 (by ring)
  have l10 := iter_even (k' := 10) (rhs' := 512 * v + 46) (by decide) rfl l9 (by ring)
  have l11 := iter_even (k' := 11) (rhs' := 256 * v + 23) (by decide) rfl l10 (by ring)
  have l12 := iter_odd_div3 (d := 9) (k' := 12) (rhs' := 128 * v + 16) rfl (by decide) rfl l11 (by ring)
  have l13 := iter_even (k' := 13) (rhs' := 64 * v + 8) (by decide) rfl l12 (by ring)
  have l14 := iter_even (k' := 14) (rhs' := 32 * v + 4) (by decide) rfl l13 (by ring)
  have l15 := iter_even (k' := 15) (rhs' := 16 * v + 2) (by decide) rfl l14 (by ring)
  have l16 := iter_even (k' := 16) (rhs' := 8 * v + 1) (by decide) rfl l15 (by ring)
  have l17 := iter_odd_div3 (d := 3) (k' := 17) (rhs' := 4 * v + 2) rfl (by decide) rfl l16 (by ring)
  have l18 := iter_even (k' := 18) (rhs' := 2 * v + 1) (by decide) rfl l17 (by ring)
  have l19Z := iter_odd_div3 (d := 1) (k' := 19) (rhs' := v + 1) rfl (by decide) rfl l18 (by ring)
  have l19 : shortcutStep^[19] c = v + 1 := by omega
  clear l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19Z hrel
  refine ⟨by omega, by omega, ?_, l19⟩
  rw [h1_lower_shift6, u11]
  omega

/-- Lower-lock Row-314 escape: on `q = 168 + 243*u` with `112 + 729*q = 2^H * w` (`8 ≤ H`,
    `2*k ≤ H - 8`), the physically smaller Row-314 helper `c = 12754 + 18432*u` (`c % 576 = 82`,
    `7*c < B`) routes the locked lower arm `B` onto `3^k * 2^(H - 8 - 2k) * w + 1`. -/
theorem h1_lower_lock_row314_escape {V : ℕ → ℕ} {A : ℕ → Prop} {u H w k : ℕ}
    (hH : 8 ≤ H) (hk : 2 * k ≤ H - 8)
    (hlock : 112 + 729 * (168 + 243 * u) = 2 ^ H * w)
    (adm : A (12754 + 18432 * u))
    (fee : V (12754 + 18432 * u) < V (82 + 576 * (168 + 243 * u))) :
    EqvGen (Edge V (82 + 576 * (168 + 243 * u)) A) (82 + 576 * (168 + 243 * u))
      (3 ^ k * 2 ^ (H - 8 - 2 * k) * w + 1) := by
  set c := 12754 + 18432 * u
  set B := 82 + 576 * (168 + 243 * u)
  have hv : 112 + 729 * (168 + 243 * u) = 256 * (2 ^ (H - 8) * w) := by
    rw [hlock, pow_split hH, Nat.mul_assoc]; norm_num
  obtain ⟨_, _, hmeet, h19⟩ := h1_lower_row314_facts hv
  have pB := orbit_path V B A 6 B
  have p9c : EqvGen (Edge V B A) (9 * c - 1) (shortcutStep^[6] B) :=
    hmeet ▸ orbit_path V B A 11 (9 * c - 1)
  have edge : EqvGen (Edge V B A) c (9 * c - 1) :=
    EqvGen.rel _ _ (Or.inr ⟨adm, by omega, by omega, fee, rfl⟩)
  have hc_lo : shortcutStep^[2 * k + 19] c = 3 ^ k * 2 ^ (H - 8 - 2 * k) * w + 1 := by
    rw [iterate_add_apply, h19]
    have hsplit : 2 ^ (H - 8) * w = 2 ^ (2 * k) * (2 ^ (H - 8 - 2 * k) * w) := by
      rw [pow_split hk, Nat.mul_assoc]
    rw [hsplit, pos_cycle_descent_two, ← Nat.mul_assoc]
  have pc : EqvGen (Edge V B A) c (3 ^ k * 2 ^ (H - 8 - 2 * k) * w + 1) := by
    simpa only [hc_lo] using orbit_path V B A (2 * k + 19) c
  exact EqvGen.trans _ _ _ pB
    (EqvGen.trans _ _ _ (EqvGen.symm _ _ p9c)
      (EqvGen.trans _ _ _ (EqvGen.symm _ _ edge) pc))

/-! ### 6. Blocked-component constraints and generic decoupled-basin bridge -/

/-- Blocked-component constraint for the zero-landing `-5` core jump (`c₀ = -19/27`). -/
theorem blocked_neg5_zero {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {N x₀ x a r w c : ℕ}
    (blocked : ∀ y, 0 < y → y ≤ N → ¬EqvGen (Edge V B A) x₀ y)
    (comp : EqvGen (Edge V B A) x₀ x)
    (wp : 0 < w) (har : 1 ≤ a + 3 * r)
    (hx : x + 5 = 2 ^ a * 3 ^ (2 * r) * w)
    (hc : 27 * c + 19 = 2 ^ (a + 3 * r + 2) * w)
    (adm : A c) (cu : c % 9 = 1) (fee : V c < V B) : N < w := by
  by_contra h
  exact blocked w wp (Nat.le_of_not_lt h)
    (EqvGen.trans _ _ _ comp (neg5_zero_jump_path wp har hx hc adm cu fee))

/-- Blocked-component constraint for the zero-landing `-7` core jump (`c₀ = -2/3`). -/
theorem blocked_neg7_zero {V : ℕ → ℕ} {B : ℕ} {A : ℕ → Prop} {N x₀ x a r w c : ℕ}
    (blocked : ∀ y, 0 < y → y ≤ N → ¬EqvGen (Edge V B A) x₀ y)
    (comp : EqvGen (Edge V B A) x₀ x)
    (wp : 0 < w) (hm : 2 ≤ a + 3 * r)
    (hx : x + 7 = 2 ^ a * 3 ^ (2 * r + 1) * w)
    (hc : 3 * c + 2 = 2 ^ (a + 3 * r) * w)
    (adm : A c) (cu : c % 9 = 1) (fee : V c < V B) : N < w := by
  by_contra h
  exact blocked w wp (Nat.le_of_not_lt h)
    (EqvGen.trans _ _ _ comp (neg7_jump_path wp hm hx hc adm cu fee))

/-- Generic decoupled-arm basin bridge: if `[1, N]` is connected in `EqvGen (Edge V B A)`
    (e.g. via `Row314GlobalLinearPrice.compare` at *any* row-10 tariff, not only `2^4096`),
    then routing the two arms independently into `[1, N]` yields `Uniform V B A`. -/
theorem uniform_of_decoupled_basin {V : ℕ → ℕ} {B N a a' : ℕ} {A : ℕ → Prop}
    (basin : ∀ x y, 0 < x → x ≤ N → 0 < y → y ≤ N → EqvGen (Edge V B A) x y)
    (lo : EqvGen (Edge V B A) B a) (hi : EqvGen (Edge V B A) (9 * B - 1) a')
    (ap : 0 < a) (ale : a ≤ N) (ap' : 0 < a') (ale' : a' ≤ N) :
    Uniform V B A :=
  (uniform_iff_connected V B A).mpr
    (EqvGen.trans _ _ _ lo (EqvGen.trans _ _ _ (basin a a' ap ale ap' ale') (EqvGen.symm _ _ hi)))

/-- Direct closure of 100% of the deep H1 upper lock once the single helper `208 + 1458*q` is
    affordable and the connected basin reaches `3^(r+5) * w + 2`. -/
theorem h1_upper_lock_uniform_of_basin {V : ℕ → ℕ} {A : ℕ → Prop} {q r w N : ℕ}
    (hlock : 940 + 6561 * q = 2 ^ (12 + 2 * r) * w)
    (adm : A (208 + 1458 * q)) (fee : V (208 + 1458 * q) < V (82 + 576 * q))
    (basin : ∀ x y, 0 < x → x ≤ N → 0 < y → y ≤ N →
      EqvGen (Edge V (82 + 576 * q) A) x y)
    (hN : 3 ^ (r + 5) * w + 2 ≤ N) :
    Uniform V (82 + 576 * q) A := by
  obtain ⟨hlo, hhi⟩ := h1_upper_lock_pair_sync (V := V) (A := A) hlock adm fee
  have p_lo : EqvGen (Edge V (82 + 576 * q) A) (82 + 576 * q) (3 ^ (r + 5) * w + 2) := by
    simpa only [hlo] using orbit_path V (82 + 576 * q) A (18 + 2 * r) (82 + 576 * q)
  have hle1 : 3 ^ (r + 4) * w + 1 ≤ N := by
    have hpow : 3 ^ (r + 4) ≤ 3 ^ (r + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul_right w hpow
    omega
  exact uniform_of_decoupled_basin basin p_lo hhi (by omega) hN (by omega) hle1

#print axioms neg7_jump_path
#print axioms neg10_jump_path
#print axioms neg5_of_neg7_jump_path
#print axioms neg5_zero_jump_path
#print axioms neg5_one_jump_path
#print axioms h1_upper_lock_escape
#print axioms h1_upper_lock_pair_sync
#print axioms neg17_one_jump_path
#print axioms h1_lower_lock_row314_escape
#print axioms blocked_neg5_zero
#print axioms blocked_neg7_zero
#print axioms uniform_of_decoupled_basin
#print axioms h1_upper_lock_uniform_of_basin
end CollatzConjecture.Row314CycleCoreJump
