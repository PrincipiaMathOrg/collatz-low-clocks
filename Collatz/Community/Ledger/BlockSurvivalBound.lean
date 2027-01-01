import Collatz.Community.Ledger.RecordInequality

/-!
# Survival forces odd departures: the per-row lower bound of the 64-step brief

For the shortcut map `T` (`T(2x) = x`, `T(2x+1) = 3x+2`), with `J t x` the number of odd inputs
among the first `t` steps (`RecordInequality.J`) and `D t x = 2 J t x - t`:

* `growth`: if every value at dates `0, …, t-1` is at least 16, then
  `2^t · 16^J · T^t x ≤ 49^J · x` (each odd step multiplies by at most `49/32`).
* `odd_count_of_survival`: if moreover `T^t x ≥ 1` and `x ≤ 2^ρ`, then `3t ≤ 5J + 3ρ`
  (from `49^3 < 2^5 · 16^3`). Equivalently `5 D_t ≥ t - 6ρ`.
* `block_lower_bound`: with `L = 64 m` and blocks `W_j = D_64 (T^{64 j} r)`,
  `28 m - 24 ρ ≤ ∑_{j<m} (W_j^2 - 128)`.

This is the left inequality of the box in n-a9bd8a5d1a §3 (`28 m_n - 24 log₂ R ≤ ∑_j F_nj`), with
`log₂ R` replaced by any `ρ` with `r ≤ 2^ρ`. `reach_one_small` checks that all starts 1..15
reach 1.
-/

namespace CollatzConjecture.BlockSurvivalBound

open CollatzConjecture CollatzConjecture.RecordInequality

/-- Odd minus even departures in the first `t` steps from `x`. -/
def D (t x : ℕ) : ℤ := 2 * (J t x : ℤ) - (t : ℤ)

theorem J_add (a b x : ℕ) : J (a + b) x = J a x + J b (shortcutStep^[a] x) := by
  unfold J
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm a i, Function.iterate_add_apply]

theorem J_blocks (m r : ℕ) :
    J (64 * m) r = ∑ j ∈ Finset.range m, J 64 (shortcutStep^[64 * j] r) := by
  induction m with
  | zero => simp [J]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, show 64 * (m + 1) = 64 * m + 64 by ring, J_add]

theorem D_blocks (m r : ℕ) :
    ∑ j ∈ Finset.range m, D 64 (shortcutStep^[64 * j] r) = D (64 * m) r := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (J_blocks m r)
  push_cast at h
  unfold D
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← h, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  push_cast
  ring

/-- Each odd step from a value `≥ 16` multiplies by at most `49/32`; each even step by `1/2`. -/
theorem growth : ∀ t x : ℕ, (∀ i < t, 16 ≤ shortcutStep^[i] x) →
    2 ^ t * 16 ^ J t x * shortcutStep^[t] x ≤ 49 ^ J t x * x := by
  intro t
  induction t with
  | zero => intro x _; simp [J]
  | succ t ih =>
    intro x h
    have h0 : 16 ≤ x := by simpa using h 0 (by omega)
    have h' : ∀ i < t, 16 ≤ shortcutStep^[i] (shortcutStep x) := by
      intro i hi
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    have ih' := ih _ h'
    rw [Function.iterate_succ_apply, J_succ]
    generalize J t (shortcutStep x) = j at ih' ⊢
    generalize shortcutStep^[t] (shortcutStep x) = Y at ih' ⊢
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hT : 2 * shortcutStep x = x := by
        rw [shortcutStep_of_mod_two_eq_zero hx]; omega
      rw [hx]
      calc 2 ^ (t + 1) * 16 ^ (0 + j) * Y = 2 * (2 ^ t * 16 ^ j * Y) := by ring
        _ ≤ 2 * (49 ^ j * shortcutStep x) := Nat.mul_le_mul_left 2 ih'
        _ = 49 ^ j * (2 * shortcutStep x) := by ring
        _ = 49 ^ (0 + j) * x := by rw [hT]; ring
    · have hT : 2 * shortcutStep x = 3 * x + 1 := by
        rw [shortcutStep_of_mod_two_eq_one hx]; omega
      rw [hx]
      calc 2 ^ (t + 1) * 16 ^ (1 + j) * Y = 32 * (2 ^ t * 16 ^ j * Y) := by ring
        _ ≤ 32 * (49 ^ j * shortcutStep x) := Nat.mul_le_mul_left 32 ih'
        _ = 49 ^ j * (16 * (2 * shortcutStep x)) := by ring
        _ ≤ 49 ^ j * (49 * x) := by apply Nat.mul_le_mul_left; omega
        _ = 49 ^ (1 + j) * x := by ring

/-- Survival above 16 from `x ≤ 2^ρ` to a positive value forces `3t ≤ 5J + 3ρ`. -/
theorem odd_count_of_survival {t x ρ : ℕ} (h16 : ∀ i < t, 16 ≤ shortcutStep^[i] x)
    (h1 : 1 ≤ shortcutStep^[t] x) (hx : x ≤ 2 ^ ρ) : 3 * t ≤ 5 * J t x + 3 * ρ := by
  have g := growth t x h16
  obtain ⟨j, hj⟩ : ∃ j, J t x = j := ⟨_, rfl⟩
  rw [hj] at g ⊢
  have g1 : 2 ^ t * 16 ^ j ≤ 49 ^ j * 2 ^ ρ := by
    calc 2 ^ t * 16 ^ j = 2 ^ t * 16 ^ j * 1 := by ring
      _ ≤ 2 ^ t * 16 ^ j * shortcutStep^[t] x := Nat.mul_le_mul_left _ h1
      _ ≤ 49 ^ j * x := g
      _ ≤ 49 ^ j * 2 ^ ρ := Nat.mul_le_mul_left _ hx
  have g3 := Nat.pow_le_pow_left g1 3
  have e49 : (49 : ℕ) ^ (3 * j) ≤ 2 ^ (5 * j) * 16 ^ (3 * j) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) j
  have key : 2 ^ (3 * t) * 16 ^ (3 * j) ≤ 2 ^ (5 * j + 3 * ρ) * 16 ^ (3 * j) := by
    calc 2 ^ (3 * t) * 16 ^ (3 * j) = (2 ^ t * 16 ^ j) ^ 3 := by ring
      _ ≤ (49 ^ j * 2 ^ ρ) ^ 3 := g3
      _ = 49 ^ (3 * j) * 2 ^ (3 * ρ) := by ring
      _ ≤ 2 ^ (5 * j) * 16 ^ (3 * j) * 2 ^ (3 * ρ) := Nat.mul_le_mul_right _ e49
      _ = 2 ^ (5 * j + 3 * ρ) * 16 ^ (3 * j) := by ring
  have k2 : 2 ^ (3 * t) ≤ 2 ^ (5 * j + 3 * ρ) :=
    Nat.le_of_mul_le_mul_right key (by positivity)
  by_contra hc
  rw [not_le] at hc
  have : 2 ^ (5 * j + 3 * ρ) < 2 ^ (3 * t) := Nat.pow_lt_pow_right (by norm_num) hc
  omega

/-- **Per-row lower bound (n-a9bd8a5d1a §3, left inequality of the box).** If the orbit of `r`
stays `≥ 16` for the `64 m` dates `0, …, 64m-1`, is positive at date `64 m`, and `r ≤ 2^ρ`, then
the block statistic `F_j = W_j^2 - 128`, `W_j = D_64 (T^{64 j} r)`, satisfies
`28 m - 24 ρ ≤ ∑_{j<m} F_j`. -/
theorem block_lower_bound {m r ρ : ℕ} (h16 : ∀ i < 64 * m, 16 ≤ shortcutStep^[i] r)
    (h1 : 1 ≤ shortcutStep^[64 * m] r) (hr : r ≤ 2 ^ ρ) :
    28 * (m : ℤ) - 24 * (ρ : ℤ) ≤
      ∑ j ∈ Finset.range m, ((D 64 (shortcutStep^[64 * j] r)) ^ 2 - 128) := by
  have hc := odd_count_of_survival h16 h1 hr
  have hsum : ∑ j ∈ Finset.range m, (20 * D 64 (shortcutStep^[64 * j] r) - 228) ≤
      ∑ j ∈ Finset.range m, ((D 64 (shortcutStep^[64 * j] r)) ^ 2 - 128) :=
    Finset.sum_le_sum (fun j _ => by nlinarith [sq_nonneg (D 64 (shortcutStep^[64 * j] r) - 10)])
  have hl : ∑ j ∈ Finset.range m, (20 * D 64 (shortcutStep^[64 * j] r) - 228) =
      20 * D (64 * m) r - 228 * (m : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, D_blocks, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have hD : D (64 * m) r = 2 * (J (64 * m) r : ℤ) - 64 * (m : ℤ) := by
    unfold D; push_cast; ring
  have hc' : (3 * (64 * (m : ℤ))) ≤ 5 * (J (64 * m) r : ℤ) + 3 * (ρ : ℤ) := by
    exact_mod_cast hc
  rw [hl, hD] at hsum
  linarith

/-- All starts `1, …, 15` reach 1 within 20 shortcut steps (n-a9bd8a5d1a §3). -/
theorem reach_one_small : ∀ x < 16, 1 ≤ x → ∃ t < 20, shortcutStep^[t] x = 1 := by
  decide

end CollatzConjecture.BlockSurvivalBound
