/-
The face-price -1 mixed orbit gate floor.

Formalizes the obstruction of Principia Collatz findings n-df14fbe044 for mixed affine
states (x, y) with y = x + alpha, initial x = -1, y = 8, alpha = 9.

The ternary coordinate is carried as Y = y + 1 = c / 2 ^ k on an integer pair (k, c),
because the two admitted backward letters act on Y by
  D : Y -> 2 * Y - 1      (the backward even step (x, y) -> (2x, 2y))
  I : Y -> 2 * Y / 3      (the backward odd step (x, y) -> ((2x-1)/3, (2y-1)/3))
and I is admitted exactly when 3 divides c, which is the ternary guard that keeps the
denominator a power of two.

Self-contained: no Collatz module is imported.
-/
import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CollatzConjecture.FacePriceMinusOneDyadicFloor

/-! ## 0. Elementary power bounds -/

private theorem one_le_three_pow (n : ℕ) : (1 : ℤ) ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; linarith

private theorem two_pow_le_three_pow (n : ℕ) : (2 : ℤ) ^ n ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (0 : ℤ) ≤ 3 ^ n := by positivity
    rw [pow_succ, pow_succ]; linarith

private theorem two_two_pow_le (k : ℕ) : 2 * (2 : ℤ) ^ k ≤ 3 ^ (k + 1) := by
  have h : (2 : ℤ) ^ (k + 1) ≤ 3 ^ (k + 1) := two_pow_le_three_pow (k + 1)
  have e : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  linarith [e ▸ h]

/-- From level three on, the dyadic floor alone already forces `y >= 8`. -/
private theorem nine_two_pow_le : ∀ k : ℕ, 3 ≤ k → 9 * (2 : ℤ) ^ k ≤ 3 ^ (k + 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    have h : (0 : ℤ) ≤ 3 ^ (n + 1) := by positivity
    rw [pow_succ, pow_succ]; linarith

private theorem three_pow_odd (n : ℕ) : (3 : ℤ) ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨A, hA⟩ : ∃ A : ℤ, (3 : ℤ) ^ n = A := ⟨_, rfl⟩
    rw [pow_succ, hA]
    rw [hA] at ih
    omega

private theorem two_pow_even (k : ℕ) (hk : 1 ≤ k) : (2 : ℤ) ^ k % 2 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ, (2 : ℤ) ^ j = A := ⟨_, rfl⟩
  rw [pow_succ, hA]
  omega

/-! ## 1. The mod-4 phase and the selector level pair

The phase of `B = 2 ^ d * u` with `u` odd is the physical residue `3 ^ (d+1) * u mod 4`.
One extra odd step flips it, which is what pins the selector to a level pair. -/

/-- One odd step flips the physical mod-4 phase of an odd cofactor. -/
theorem phase_flip (m u : ℕ) (hu : u % 2 = 1) :
    (3 ^ (m + 1) * u) % 4 = 3 ↔ ¬ ((3 ^ m * u) % 4 = 3) := by
  have h3 : (3 : ℕ) ^ m % 2 = 1 := by
    rw [Nat.pow_mod]; simp
  have hodd : (3 ^ m * u) % 2 = 1 := by
    rw [Nat.mul_mod, h3, hu]
  have hmod : (3 ^ m * u) % 4 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num : (2 : ℕ) ∣ 4)]; exact hodd
  have hlt : (3 ^ m * u) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hstep : (3 ^ (m + 1) * u) % 4 = (3 * ((3 ^ m * u) % 4)) % 4 := by
    rw [show 3 ^ (m + 1) * u = 3 * (3 ^ m * u) by ring, Nat.mul_mod]
  omega

/-- The selector of the singular level `s`: it steps down when the physical phase at
exponent `d + s - 1` is `3`, and up otherwise.  It starts at level `2`. -/
def level (d u : ℕ) : ℕ → ℕ
  | 0 => 2
  | (n + 1) =>
      if 3 ^ (d + level d u n - 1) * u % 4 = 3 then level d u n - 1 else level d u n + 1

/-- The two levels reachable from the start, named by the phase. -/
def other (d u : ℕ) : ℕ := if 3 ^ (d + 1) * u % 4 = 3 then 1 else 3

private theorem step_from_two (d u n : ℕ) (h : level d u n = 2) :
    level d u (n + 1) = other d u := by
  show (if 3 ^ (d + level d u n - 1) * u % 4 = 3 then level d u n - 1 else level d u n + 1)
      = other d u
  rw [h, show d + 2 - 1 = d + 1 from by omega]
  unfold other
  split <;> simp

private theorem step_to_two (d u n : ℕ) (hu : u % 2 = 1) (h : level d u n = other d u) :
    level d u (n + 1) = 2 := by
  show (if 3 ^ (d + level d u n - 1) * u % 4 = 3 then level d u n - 1 else level d u n + 1) = 2
  rw [h]
  unfold other
  by_cases hph : 3 ^ (d + 1) * u % 4 = 3
  · -- level is 1, and the test at exponent `d` fails by the phase flip
    have hd : ¬ (3 ^ d * u % 4 = 3) := (phase_flip d u hu).mp hph
    rw [if_pos hph, show d + 1 - 1 = d from by omega]
    rw [if_neg hd]
  · -- level is 3, and the test at exponent `d + 2` holds by the phase flip
    have hd : 3 ^ (d + 2) * u % 4 = 3 := by
      refine (phase_flip (d + 1) u hu).mpr hph
    rw [if_neg hph, show d + 3 - 1 = d + 2 from by omega]
    rw [if_pos hd]

/-- The selector is two-periodic: level `2` on even indices, `other d u` on odd ones. -/
theorem level_two_step (d u : ℕ) (hu : u % 2 = 1) :
    ∀ j, level d u (2 * j) = 2 ∧ level d u (2 * j + 1) = other d u := by
  intro j
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    exact step_from_two d u 0 rfl
  | succ j ih =>
    have h1 : level d u (2 * j + 1) = other d u := ih.2
    have h2 : level d u (2 * (j + 1)) = 2 := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 from by ring]
      exact step_to_two d u _ hu h1
    exact ⟨h2, by
      rw [show 2 * (j + 1) + 1 = (2 * (j + 1)) + 1 from by ring]
      exact step_from_two d u _ h2⟩

/-- The level pair: the selector stays inside `{1, 2}` or inside `{2, 3}`, decided by the
initial physical phase.  It never visits both `1` and `3`. -/
theorem level_pair (d u : ℕ) (hu : u % 2 = 1) :
    (∀ n, level d u n = 1 ∨ level d u n = 2) ∨ (∀ n, level d u n = 2 ∨ level d u n = 3) := by
  by_cases hph : 3 ^ (d + 1) * u % 4 = 3
  · left
    intro n
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · right; rw [hj, show j + j = 2 * j from by ring]; exact (level_two_step d u hu j).1
    · left
      rw [hj, show 2 * j + 1 = 2 * j + 1 from rfl, (level_two_step d u hu j).2]
      unfold other; rw [if_pos hph]
  · right
    intro n
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · left; rw [hj, show j + j = 2 * j from by ring]; exact (level_two_step d u hu j).1
    · right
      rw [hj, (level_two_step d u hu j).2]
      unfold other; rw [if_neg hph]

theorem upper_start (d u : ℕ) : level d u 0 = 2 := rfl

/-! ## 2. The carried pair, the dyadic gate floor, and the two admitted letters -/

/-- `val k c` is the rational `c / 2 ^ k`.  The ternary coordinate of a mixed state is
`Y = y + 1 = val k c`. -/
def val (k : ℕ) (c : ℤ) : ℚ := (c : ℚ) / 2 ^ k

/-- The ternary coordinate `y` itself. -/
def yOf (k : ℕ) (c : ℤ) : ℚ := val k c - 1

/-- The dyadic admission floor of n-df14fbe044, carried on the reduced pair `(k, c)` with
`y + 1 = c / 2 ^ k`: at an integral state the coordinate is at least `1`, and at a reduced
denominator `2 ^ k` with `k >= 1` the numerator is odd and at least `3 ^ (k+1)`, i.e.
`y + 1 >= 3 * (3/2) ^ k`. -/
structure Floor (k : ℕ) (c : ℤ) : Prop where
  intg : k = 0 → 2 ≤ c
  frac : 1 ≤ k → c % 2 = 1 ∧ (3 : ℤ) ^ (k + 1) ≤ c

/-- Backward doubling `D`: `(x, y) -> (2x, 2y)`, i.e. `Y -> 2 * Y - 1`. -/
def stepD : ℕ → ℤ → ℕ × ℤ
  | 0, c => (0, 2 * c - 1)
  | (k + 1), c => (k, c - 2 ^ k)

/-- Backward odd step `I`: `(x, y) -> ((2x-1)/3, (2y-1)/3)`, i.e. `Y -> 2 * Y / 3`.
Admitted exactly when `3 ∣ c`. -/
def stepI : ℕ → ℤ → ℕ × ℤ
  | 0, c => (0, 2 * (c / 3))
  | (k + 1), c => (k, c / 3)

theorem stepD_zero (c : ℤ) : stepD 0 c = (0, 2 * c - 1) := rfl
theorem stepD_succ (k : ℕ) (c : ℤ) : stepD (k + 1) c = (k, c - 2 ^ k) := rfl
theorem stepI_zero (c : ℤ) : stepI 0 c = (0, 2 * (c / 3)) := rfl
theorem stepI_succ (k : ℕ) (c : ℤ) : stepI (k + 1) c = (k, c / 3) := rfl

/-- `stepD` really is `Y -> 2 * Y - 1` on the rational coordinate. -/
theorem val_stepD (k : ℕ) (c : ℤ) :
    val (stepD k c).1 (stepD k c).2 = 2 * val k c - 1 := by
  cases k with
  | zero =>
    rw [stepD_zero]
    simp only [val, pow_zero, div_one]
    push_cast
    ring
  | succ k =>
    rw [stepD_succ]
    have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
    simp only [val, pow_succ]
    push_cast
    field_simp

/-- `stepI` really is `Y -> 2 * Y / 3` on the rational coordinate, under the guard. -/
theorem val_stepI (k : ℕ) (c : ℤ) (h3 : (3 : ℤ) ∣ c) :
    val (stepI k c).1 (stepI k c).2 = 2 * val k c / 3 := by
  obtain ⟨m, rfl⟩ := h3
  have hdiv : (3 : ℤ) * m / 3 = m := Int.mul_ediv_cancel_left m (by norm_num)
  cases k with
  | zero =>
    rw [stepI_zero]
    simp only [val, pow_zero, div_one, hdiv]
    push_cast
    ring
  | succ k =>
    rw [stepI_succ]
    have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
    simp only [val, pow_succ, hdiv]
    push_cast
    field_simp

/-- The dyadic floor is preserved by `D`. -/
theorem floor_D {k : ℕ} {c : ℤ} (h : Floor k c) : Floor (stepD k c).1 (stepD k c).2 := by
  match k with
  | 0 =>
    have hc := h.intg rfl
    rw [stepD_zero]
    exact ⟨fun _ => by simpa using by omega, fun hk => absurd hk (by simp)⟩
  | 1 =>
    obtain ⟨hpar, hge⟩ := h.frac (le_refl 1)
    have h9 : (9 : ℤ) ≤ c := by norm_num at hge; linarith
    rw [stepD_succ]
    refine ⟨fun _ => ?_, fun hk => absurd hk (by simp)⟩
    simp only
    norm_num
    omega
  | (j + 2) =>
    obtain ⟨hpar, hge⟩ := h.frac (by omega)
    rw [stepD_succ]
    refine ⟨fun hk => absurd hk (by simp), fun _ => ⟨?_, ?_⟩⟩
    · simp only
      have he : (2 : ℤ) ^ (j + 1) % 2 = 0 := two_pow_even (j + 1) (by omega)
      obtain ⟨A, hA⟩ : ∃ A : ℤ, (2 : ℤ) ^ (j + 1) = A := ⟨_, rfl⟩
      rw [hA] at he ⊢
      omega
    · simp only
      -- 3 ^ (j+2) ≤ c - 2 ^ (j+1), from 3 ^ (j+3) ≤ c and 2 ^ (j+1) ≤ 2 * 3 ^ (j+2)
      have hb : (2 : ℤ) ^ (j + 1) ≤ 2 * 3 ^ (j + 2) := by
        have h1 : (2 : ℤ) ^ (j + 1) ≤ 3 ^ (j + 1) := two_pow_le_three_pow (j + 1)
        have h2 : (3 : ℤ) ^ (j + 1) ≤ 3 ^ (j + 2) := by
          have e : (3 : ℤ) ^ (j + 2) = 3 ^ (j + 1) * 3 := by ring
          have hp : (0 : ℤ) ≤ 3 ^ (j + 1) := by positivity
          rw [e]; linarith
        have h3 : (0 : ℤ) ≤ 3 ^ (j + 2) := by positivity
        linarith
      have hc3 : (3 : ℤ) ^ (j + 2 + 1) ≤ c := hge
      have he : (3 : ℤ) ^ (j + 3) = 3 * 3 ^ (j + 2) := by ring
      rw [show j + 2 + 1 = j + 3 from by ring, he] at hc3
      linarith

/-- The dyadic floor is preserved by every admitted `I`. -/
theorem floor_I {k : ℕ} {c : ℤ} (h : Floor k c) (h3 : (3 : ℤ) ∣ c) :
    Floor (stepI k c).1 (stepI k c).2 := by
  obtain ⟨m, rfl⟩ := h3
  have hdiv : (3 : ℤ) * m / 3 = m := Int.mul_ediv_cancel_left m (by norm_num)
  match k with
  | 0 =>
    have hc := h.intg rfl
    rw [stepI_zero, hdiv]
    exact ⟨fun _ => by omega, fun hk => absurd hk (by simp)⟩
  | 1 =>
    obtain ⟨hpar, hge⟩ := h.frac (le_refl 1)
    have h9 : (9 : ℤ) ≤ 3 * m := by norm_num at hge; linarith
    rw [stepI_succ, hdiv]
    exact ⟨fun _ => by omega, fun hk => absurd hk (by simp)⟩
  | (j + 2) =>
    obtain ⟨hpar, hge⟩ := h.frac (by omega)
    rw [stepI_succ, hdiv]
    refine ⟨fun hk => absurd hk (by simp), fun _ => ⟨by omega, ?_⟩⟩
    -- 3 ^ (j+2) ≤ m, from 3 ^ (j+3) ≤ 3 * m
    have he : (3 : ℤ) ^ (j + 2 + 1) = 3 * 3 ^ (j + 2) := by ring
    rw [he] at hge
    linarith

/-! ## 3. What the floor says about the rational coordinate -/

/-- The floor gives `y >= 1` at every state. -/
theorem floor_ge_one {k : ℕ} {c : ℤ} (h : Floor k c) : (2 : ℚ) ≤ val k c := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hc : (2 : ℤ) ≤ c := h.intg rfl
    have hq : (2 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
    simpa [val] using hq
  · have key : 2 * (2 : ℤ) ^ k ≤ c := le_trans (two_two_pow_le k) (h.frac hk).2
    have keyQ : 2 * (2 : ℚ) ^ k ≤ (c : ℚ) := by exact_mod_cast key
    have hk2 : (0 : ℚ) < 2 ^ k := by positivity
    have e : val k c - 2 = ((c : ℚ) - 2 * 2 ^ k) / 2 ^ k := by
      rw [val]; field_simp
    have hn : (0 : ℚ) ≤ ((c : ℚ) - 2 * 2 ^ k) / 2 ^ k :=
      div_nonneg (by linarith) (le_of_lt hk2)
    linarith

/-- The geometric form of the floor: at a reduced denominator `2 ^ k` with `k >= 1`,
`y + 1 >= 3 * (3/2) ^ k`. -/
theorem floor_bound {k : ℕ} {c : ℤ} (h : Floor k c) (hk : 1 ≤ k) :
    3 * ((3 : ℚ) / 2) ^ k ≤ val k c := by
  have key : (3 : ℚ) ^ (k + 1) ≤ (c : ℚ) := by exact_mod_cast (h.frac hk).2
  have hk2 : (0 : ℚ) < 2 ^ k := by positivity
  have e : val k c - 3 * ((3 : ℚ) / 2) ^ k = ((c : ℚ) - 3 ^ (k + 1)) / 2 ^ k := by
    rw [val, div_pow, pow_succ]; field_simp
  have hn : (0 : ℚ) ≤ ((c : ℚ) - 3 ^ (k + 1)) / 2 ^ k :=
    div_nonneg (by linarith) (le_of_lt hk2)
  linarith

/-- The reduced representation is unique, so "reduced denominator `2 ^ k`" is well posed. -/
private theorem mul_two_pow_odd {j : ℕ} {c c' : ℤ} (hc' : c' % 2 = 1)
    (h : c * 2 ^ j = c') : j = 0 := by
  rcases j with _ | n
  · rfl
  · exfalso
    obtain ⟨A, hA⟩ : ∃ A : ℤ, c * 2 ^ n = A := ⟨_, rfl⟩
    have h2 : c' = 2 * A := by rw [← h, pow_succ, ← hA]; ring
    omega

private theorem exponent_unique_aux {k j : ℕ} {c c' : ℤ} (hc' : c' % 2 = 1)
    (h : val k c = val (k + j) c') : j = 0 ∧ c = c' := by
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have h2' : (2 : ℚ) ^ (k + j) ≠ 0 := by positivity
  rw [val, val, div_eq_div_iff h2 h2'] at h
  have hcross : c * 2 ^ (k + j) = c' * 2 ^ k := by exact_mod_cast h
  have hz : (2 : ℤ) ^ k ≠ 0 := by positivity
  have hstep : (c * 2 ^ j) * 2 ^ k = c' * 2 ^ k := by
    rw [← hcross, pow_add]; ring
  have hcc : c * 2 ^ j = c' := mul_right_cancel₀ hz hstep
  have hj : j = 0 := mul_two_pow_odd hc' hcc
  subst hj
  refine ⟨rfl, ?_⟩
  rw [pow_zero, mul_one] at hcc
  exact hcc

theorem exponent_unique {k k' : ℕ} {c c' : ℤ} (hc : c % 2 = 1) (hc' : c' % 2 = 1)
    (h : val k c = val k' c') : k = k' ∧ c = c' := by
  rcases Nat.le_total k k' with hle | hle
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨hj, hcc⟩ := exponent_unique_aux hc' h
    exact ⟨by omega, hcc⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨hj, hcc⟩ := exponent_unique_aux hc h.symm
    exact ⟨by omega, hcc.symm⟩

/-! ## 4. The ternary guard is forced, not assumed -/

private theorem three_dvd_of_dvd_mul_two_pow :
    ∀ (n : ℕ) (c : ℤ), (3 : ℤ) ∣ c * 2 ^ n → (3 : ℤ) ∣ c := by
  intro n
  induction n with
  | zero => intro c h; simpa using h
  | succ n ih =>
    intro c h
    refine ih c ?_
    obtain ⟨A, hA⟩ : ∃ A : ℤ, c * 2 ^ n = A := ⟨_, rfl⟩
    have h2 : c * 2 ^ (n + 1) = 2 * A := by rw [pow_succ, ← hA]; ring
    rw [h2] at h
    rw [hA]
    omega

/-- The backward odd step keeps the denominator a power of two only when `3 ∣ c`.
So the guard in `stepI` is exactly the admissibility condition, not an extra hypothesis. -/
theorem three_dvd {k k' : ℕ} {c c' : ℤ} (h : 2 * val k c / 3 = val k' c') :
    (3 : ℤ) ∣ c := by
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have h2' : (2 : ℚ) ^ k' ≠ 0 := by positivity
  have hq : 2 * (c : ℚ) * 2 ^ k' = 3 * ((c' : ℚ) * 2 ^ k) := by
    rw [val, val] at h
    field_simp at h
    linarith
  have hz : 2 * c * 2 ^ k' = 3 * (c' * 2 ^ k) := by exact_mod_cast hq
  have hdvd : (3 : ℤ) ∣ 2 * c * 2 ^ k' := ⟨c' * 2 ^ k, hz⟩
  have h1 : (3 : ℤ) ∣ (2 * c) * 2 ^ k' := hdvd
  have h2c : (3 : ℤ) ∣ 2 * c := three_dvd_of_dvd_mul_two_pow k' (2 * c) h1
  omega

/-! ## 5. Singular tops satisfy the floor exactly when the level is at least one -/

/-- A singular top with `alpha = 2 ^ p * 3 ^ q`, `x = -1` and level `s = p + q = j + 1 >= 1`,
in the fractional shape `q = k + s`: here `y + 1 = 3 ^ (k + s) / 2 ^ k`. -/
theorem floor_top_fractional (j k : ℕ) : Floor k (3 ^ (k + 1 + j)) := by
  refine ⟨fun hk => ?_, fun _ => ⟨three_pow_odd _, ?_⟩⟩
  · subst hk
    have h : (1 : ℤ) ≤ 3 ^ j := one_le_three_pow j
    have e : (3 : ℤ) ^ (0 + 1 + j) = 3 * 3 ^ j := by
      rw [show 0 + 1 + j = j + 1 from by ring, pow_succ]; ring
    rw [e]; linarith
  · have h : (1 : ℤ) ≤ 3 ^ j := one_le_three_pow j
    have h0 : (0 : ℤ) ≤ 3 ^ (k + 1) := by positivity
    have e : (3 : ℤ) ^ (k + 1 + j) = 3 ^ (k + 1) * 3 ^ j := by rw [pow_add]
    rw [e]
    nlinarith

/-- A singular top in the integral shape `q <= s`: `y + 1 = 3 ^ q * 2 ^ j` with
`s = q + j >= 1`. -/
theorem floor_top_integral (q j : ℕ) (h : 1 ≤ q + j) : Floor 0 (3 ^ q * 2 ^ j) := by
  refine ⟨fun _ => ?_, fun hk => absurd hk (by simp)⟩
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hq : 1 ≤ q := by omega
    obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
    have h1 : (1 : ℤ) ≤ 3 ^ i := one_le_three_pow i
    have e : (3 : ℤ) ^ (i + 1) * 2 ^ 0 = 3 * 3 ^ i := by rw [pow_succ]; ring
    rw [e]; linarith
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 : (1 : ℤ) ≤ 3 ^ q := one_le_three_pow q
    have h2 : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
    have e : (3 : ℤ) ^ q * 2 ^ (i + 1) = 2 * (3 ^ q * 2 ^ i) := by rw [pow_succ]; ring
    rw [e]
    nlinarith

/-- The fractional top is the stated value `2 ^ s * (3/2) ^ q` with `s = j + 1`,
`q = k + 1 + j`. -/
theorem val_top_fractional (j k : ℕ) :
    val k (3 ^ (k + 1 + j)) = 2 ^ (j + 1) * ((3 : ℚ) / 2) ^ (k + 1 + j) := by
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  rw [val, div_pow, show k + 1 + j = k + (j + 1) from by ring, pow_add, pow_add]
  push_cast
  field_simp
  ring

/-! ## 6. The forward odd step and the singular top identity -/

/-- The forward odd (shortcut) step on the rational coordinate. -/
def oStep (z : ℚ) : ℚ := (3 * z + 1) / 2

theorem oStep_add_one (z : ℚ) : oStep z + 1 = (3 / 2) * (z + 1) := by
  rw [oStep]; ring

/-- `y + 1` is multiplied by `3/2` at every odd step. -/
theorem oStep_iter_add_one (n : ℕ) (z : ℚ) :
    oStep^[n] z + 1 = ((3 : ℚ) / 2) ^ n * (z + 1) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (oStep z), oStep_add_one]
    rw [pow_succ]
    ring

/-- The two-adic coordinate sits at the fixed point `-1` of the odd step. -/
theorem oStep_iter_minus_one (n : ℕ) : oStep^[n] (-1 : ℚ) = -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, oStep]
    ring

/-- After `n` odd steps a singular state `alpha = 2 ^ p * 3 ^ q`, `x = -1` is again a top of
the same level `s = p + q`, with `q` raised to `q + n`. -/
theorem singular_top (p q n : ℕ) :
    oStep^[n] ((2 : ℚ) ^ p * 3 ^ q - 1) + 1 = 2 ^ (p + q) * ((3 : ℚ) / 2) ^ (q + n) := by
  rw [oStep_iter_add_one]
  rw [show (2 : ℚ) ^ p * 3 ^ q - 1 + 1 = 2 ^ p * 3 ^ q from by ring]
  rw [div_pow, div_pow, pow_add, pow_add, pow_add]
  have h2p : (2 : ℚ) ^ p ≠ 0 := by positivity
  have h2q : (2 : ℚ) ^ q ≠ 0 := by positivity
  have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp

/-! ## 7. Reverse admission, the gap floor, and the gate failure -/

/-- Reverse admission `y = a / 2 ^ k` with `81 ∣ a - 8 * 2 ^ k`, together with the dyadic
floor, forces `y >= 8`.  At `k >= 3` the floor alone already does it; at `k <= 2` the
congruence is what decides it (minimal numerators `8`, `97`, `113`). -/
theorem admission_floor {k : ℕ} {c : ℤ} (h : Floor k c)
    (h81 : (81 : ℤ) ∣ (c - 2 ^ k) - 8 * 2 ^ k) : 9 * 2 ^ k ≤ c := by
  match k with
  | 0 =>
    have hc := h.intg rfl
    norm_num at h81 ⊢
    obtain ⟨t, ht⟩ := h81
    omega
  | 1 =>
    obtain ⟨hpar, hge⟩ := h.frac (le_refl 1)
    norm_num at hge h81 ⊢
    obtain ⟨t, ht⟩ := h81
    omega
  | 2 =>
    obtain ⟨hpar, hge⟩ := h.frac (by omega)
    norm_num at hge h81 ⊢
    obtain ⟨t, ht⟩ := h81
    omega
  | (j + 3) =>
    have hge := (h.frac (by omega)).2
    exact le_trans (nine_two_pow_le (j + 3) (by omega)) hge

/-- The rational form of reverse admission. -/
theorem reverse_admission {k : ℕ} {c : ℤ} (h : Floor k c)
    (h81 : (81 : ℤ) ∣ (c - 2 ^ k) - 8 * 2 ^ k) : (8 : ℚ) ≤ yOf k c := by
  have hi : 9 * (2 : ℤ) ^ k ≤ c := admission_floor h h81
  have hq : 9 * (2 : ℚ) ^ k ≤ (c : ℚ) := by exact_mod_cast hi
  have hk2 : (0 : ℚ) < 2 ^ k := by positivity
  have e : yOf k c - 8 = ((c : ℚ) - 9 * 2 ^ k) / 2 ^ k := by
    rw [yOf, val]; field_simp; ring
  have hn : (0 : ℚ) ≤ ((c : ℚ) - 9 * 2 ^ k) / 2 ^ k :=
    div_nonneg (by linarith) (le_of_lt hk2)
  linarith

/-- The admitted backward grammar of the mixed orbit from a top: `D` unconditionally and
`I` under the ternary guard.  `x` is the two-adic coordinate, `(k, c)` carries `y + 1`. -/
inductive Orbit (k₀ : ℕ) (c₀ : ℤ) : ℚ → ℕ → ℤ → Prop
  | top : Orbit k₀ c₀ (-1) k₀ c₀
  | D {x k c} : Orbit k₀ c₀ x k c → Orbit k₀ c₀ (2 * x) (stepD k c).1 (stepD k c).2
  | I {x k c} : Orbit k₀ c₀ x k c → (3 : ℤ) ∣ c →
      Orbit k₀ c₀ ((2 * x - 1) / 3) (stepI k c).1 (stepI k c).2

theorem reach_floor {k₀ : ℕ} {c₀ : ℤ} {x : ℚ} {k : ℕ} {c : ℤ}
    (h0 : Floor k₀ c₀) (h : Orbit k₀ c₀ x k c) : Floor k c := by
  induction h with
  | top => exact h0
  | D _ ih => exact floor_D ih
  | I _ hd ih => exact floor_I ih hd

theorem orbit_x_le {k₀ : ℕ} {c₀ : ℤ} {x : ℚ} {k : ℕ} {c : ℤ}
    (h : Orbit k₀ c₀ x k c) : x ≤ -1 := by
  induction h with
  | top => norm_num
  | D _ ih => linarith
  | I _ _ ih => linarith

/-- The excursion floor.  From any singular top satisfying the dyadic floor (level
`s >= 1`), every state of every native `D`/`I` excursion has `x <= -1`, `y >= 1` and
ternary gap `alpha = y - x >= 2`.  Since `alpha >= 2`, the forward gate `G` and the
38-interval both fail at every such state. -/
theorem excursion_floor {k₀ : ℕ} {c₀ : ℤ} {x : ℚ} {k : ℕ} {c : ℤ}
    (h0 : Floor k₀ c₀) (h : Orbit k₀ c₀ x k c) :
    x ≤ -1 ∧ 1 ≤ yOf k c ∧ 2 ≤ yOf k c - x := by
  have hx := orbit_x_le h
  have hy := floor_ge_one (reach_floor h0 h)
  refine ⟨hx, ?_, ?_⟩
  · rw [yOf]; linarith
  · rw [yOf]; linarith

/-- Every excursion state has a reduced dyadic denominator with the geometric floor. -/
theorem excursion_reduced {k₀ : ℕ} {c₀ : ℤ} {x : ℚ} {k : ℕ} {c : ℤ}
    (h0 : Floor k₀ c₀) (h : Orbit k₀ c₀ x k c) (hk : 1 ≤ k) :
    c % 2 = 1 ∧ 3 * ((3 : ℚ) / 2) ^ k ≤ yOf k c + 1 := by
  have hF := reach_floor h0 h
  refine ⟨(hF.frac hk).1, ?_⟩
  have := floor_bound hF hk
  rw [yOf]
  linarith

/-- At the floor the `R` helper `(alpha * B + x + 1) / 9` is exactly `B`. -/
theorem helper_at_floor (B : ℚ) : (9 * B + (-1) + 1) / 9 = B := by ring

/-- THE OBSTRUCTION.  On the `-1` mixed orbit, under reverse admission `y = 8 mod 81`,
the ternary gap is at least `9`; and if it equals `9` the state is pinned to exactly
`(x, y) = (-1, 8)`, where the `R` helper `(alpha * B + x + 1) / 9` returns `B` itself.
So no state of the orbit supplies a STRICT first gate at `V(B) = B`. -/
theorem no_strict_gate {k₀ : ℕ} {c₀ : ℤ} {x : ℚ} {k : ℕ} {c : ℤ}
    (h0 : Floor k₀ c₀) (h : Orbit k₀ c₀ x k c)
    (h81 : (81 : ℤ) ∣ (c - 2 ^ k) - 8 * 2 ^ k) :
    9 ≤ yOf k c - x ∧
      (yOf k c - x = 9 → x = -1 ∧ yOf k c = 8 ∧ ∀ B : ℚ, (9 * B + x + 1) / 9 = B) := by
  have hx := orbit_x_le h
  have hy : (8 : ℚ) ≤ yOf k c := reverse_admission (reach_floor h0 h) h81
  refine ⟨by linarith, fun he => ?_⟩
  have hx1 : x = -1 := by linarith
  refine ⟨hx1, by linarith, fun B => ?_⟩
  rw [hx1]
  exact helper_at_floor B

end CollatzConjecture.FacePriceMinusOneDyadicFloor
