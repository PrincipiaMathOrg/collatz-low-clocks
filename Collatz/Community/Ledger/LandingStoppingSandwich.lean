/-!
# Landing stopping-time sandwich (n-57fe460fbf, on n-723102af0f)

Shortcut map `T (2x) = x`, `T (2x+1) = 3x+2`; `J m v` counts odd departures among
`iter 0 v, …, iter (m-1) v`.

* `landing_ge_half`: a first step from `x ≥ H` into `[0,H)` lands at `≥ H/2`.
* `dvd_three_of_T`: `3 ∣ T y → 3 ∣ y` (orbits of non-multiples of 3 avoid them).
* `mul_pow_le`: `v * 3^(J m v) ≤ 2^m * iter m v`.
* `J_one`, `J_add`: after reaching 1 the orbit is the cycle `1 → 2 → 1`.
* `sandwich_upper` (inclusion (ii)): if `iter t v = 1`, `t ≤ M` and `11 M ≤ 20 J_M`, then
  `v * 3^(⌈11M/20⌉ - ⌈(M-t)/2⌉) ≤ 2^t`.
* `sandwich_lower` (inclusion (i)): if the orbit avoids 1 before time `M` and `v ≥ 1`, then
  `2^M * 3^(J M v) ≤ v * 10^(J M v)`.
-/

namespace CollatzConjecture.LandingStoppingSandwich

/-- Shortcut map `T(2x)=x`, `T(2x+1)=3x+2`. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 3 * (x / 2) + 2

/-- `iter m v = T^[m] v`. -/
def iter : Nat → Nat → Nat
  | 0, v => v
  | m + 1, v => iter m (T v)

@[simp] theorem iter_zero (v : Nat) : iter 0 v = v := rfl

/-- Odd departures among the first `m` iterates. -/
def J : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, v => v % 2 + J m (T v)

theorem landing_ge_half (H x : Nat) (hx : H ≤ x) (hT : T x < H) : H ≤ 2 * T x := by
  unfold T at *
  split <;> rename_i h <;> simp only [h, if_true, if_false] at hT <;> omega

theorem dvd_three_of_T (y : Nat) (h : T y % 3 = 0) : y % 3 = 0 := by
  unfold T at h
  split at h <;> omega

theorem step_le (v : Nat) : v * 3 ^ (v % 2) ≤ 2 * T v := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega

theorem T_pos (v : Nat) (hv : 1 ≤ v) : 1 ≤ T v := by
  unfold T; split <;> omega

theorem iter_pos (m v : Nat) (hv : 1 ≤ v) : 1 ≤ iter m v := by
  induction m generalizing v with
  | zero => simpa using hv
  | succ m ih => exact ih _ (T_pos v hv)

theorem mul_pow_le (m v : Nat) : v * 3 ^ (J m v) ≤ 2 ^ m * iter m v := by
  induction m generalizing v with
  | zero => simp [J]
  | succ m ih =>
    rw [iter, J, Nat.pow_add, Nat.pow_succ]
    have h1 := step_le v
    have h2 := ih (T v)
    calc v * (3 ^ (v % 2) * 3 ^ J m (T v))
        = (v * 3 ^ (v % 2)) * 3 ^ J m (T v) := by rw [Nat.mul_assoc]
      _ ≤ (2 * T v) * 3 ^ J m (T v) := Nat.mul_le_mul_right _ h1
      _ = 2 * (T v * 3 ^ J m (T v)) := by rw [Nat.mul_assoc]
      _ ≤ 2 * (2 ^ m * iter m (T v)) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ m * 2 * iter m (T v) := by rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm 2]

theorem J_cycle (s : Nat) : J s 1 = (s + 1) / 2 ∧ J s 2 = s / 2 := by
  induction s with
  | zero => simp [J]
  | succ s ih =>
    have t1 : T 1 = 2 := by decide
    have t2 : T 2 = 1 := by decide
    refine ⟨?_, ?_⟩
    · rw [J, t1, ih.2]; omega
    · rw [J, t2, ih.1]; omega

theorem J_one (s : Nat) : J s 1 = (s + 1) / 2 := (J_cycle s).1

theorem J_add (t s v : Nat) : J (t + s) v = J t v + J s (iter t v) := by
  induction t generalizing v with
  | zero => simp [J]
  | succ t ih =>
    rw [Nat.succ_add, J, J, ih, iter, Nat.add_assoc]

/-- Inclusion (ii): a row passing the 55% test with `iter t v = 1`, `t ≤ M`, needs
`v * 3^(⌈11M/20⌉ - ⌈(M-t)/2⌉) ≤ 2^t`, i.e. `t ≥ (0.05M - 1/2 + log₂ v / log₂ 3)/(1/log₂ 3 - 1/2)`. -/
theorem sandwich_upper (v t M : Nat) (ht : iter t v = 1) (htM : t ≤ M)
    (hS : 11 * M ≤ 20 * J M v) :
    v * 3 ^ ((11 * M + 19) / 20 - (M - t + 1) / 2) ≤ 2 ^ t := by
  have hsplit : J M v = J t v + (M - t + 1) / 2 := by
    have := J_add t (M - t) v
    rw [Nat.add_sub_cancel' htM, ht, J_one] at this
    exact this
  have hexp : (11 * M + 19) / 20 - (M - t + 1) / 2 ≤ J t v := by omega
  calc v * 3 ^ ((11 * M + 19) / 20 - (M - t + 1) / 2)
      ≤ v * 3 ^ J t v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
    _ ≤ 2 ^ t * iter t v := mul_pow_le t v
    _ = 2 ^ t := by rw [ht, Nat.mul_one]

theorem step_le_ten (v : Nat) (hv : v ≠ 1) : 2 * 3 ^ (v % 2) * T v ≤ 10 ^ (v % 2) * v := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega

theorem lower_aux (m v : Nat) (hav : ∀ i, i < m → iter i v ≠ 1) :
    2 ^ m * 3 ^ (J m v) * iter m v ≤ 10 ^ (J m v) * v := by
  induction m generalizing v with
  | zero => simp [J]
  | succ m ih =>
    have hv : v ≠ 1 := by simpa using hav 0 (Nat.succ_pos m)
    have hT : ∀ i, i < m → iter i (T v) ≠ 1 := by
      intro i hi
      have := hav (i + 1) (Nat.succ_lt_succ hi)
      simpa [iter] using this
    have h1 := step_le_ten v hv
    have h2 := ih (T v) hT
    rw [iter, J, Nat.pow_succ, Nat.pow_add 3]
    calc 2 ^ m * 2 * (3 ^ (v % 2) * 3 ^ J m (T v)) * iter m (T v)
        = (2 * 3 ^ (v % 2)) * (2 ^ m * 3 ^ J m (T v) * iter m (T v)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (2 * 3 ^ (v % 2)) * (10 ^ J m (T v) * T v) := Nat.mul_le_mul_left _ h2
      _ = 10 ^ J m (T v) * (2 * 3 ^ (v % 2) * T v) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 10 ^ J m (T v) * (10 ^ (v % 2) * v) := Nat.mul_le_mul_left _ h1
      _ = 10 ^ (v % 2 + J m (T v)) * v := by
          rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Inclusion (i): an orbit avoiding 1 before time `M` has `2^M 3^J ≤ v 10^J`,
so `J/M ≥ (1 - log₂ v / M) · log 2 / log(10/3)`. -/
theorem sandwich_lower (v M : Nat) (hv : 1 ≤ v) (hav : ∀ i, i < M → iter i v ≠ 1) :
    2 ^ M * 3 ^ (J M v) ≤ v * 10 ^ (J M v) := by
  have h := lower_aux M v hav
  have hp := iter_pos M v hv
  calc 2 ^ M * 3 ^ (J M v) = 2 ^ M * 3 ^ (J M v) * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ M * 3 ^ (J M v) * iter M v := Nat.mul_le_mul_left _ hp
    _ ≤ 10 ^ (J M v) * v := h
    _ = v * 10 ^ (J M v) := Nat.mul_comm _ _

end CollatzConjecture.LandingStoppingSandwich
