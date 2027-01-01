import Mathlib

/-!
# Cone z = 68: the exact return identity at the two 2-adic centres

Part lean-2fbdf0fb5c9e, from n-f56f758921 (tcejvan19, "second terminal verified").

On `ℤ` let `T_d z = z/2` for even `z` and `(3z+d)/2` for odd `z` (`d` odd). `T_1` is the
Collatz shortcut map, extended to negative integers.

* `iterate_add_two_pow`: for odd `d`, `T_d^[n] (w + 2^n m) = T_d^[n] w + 3^{o_n(w)} m`, where
  `o_n(w)` is the number of odd letters among the first `n` steps of `w` (Terras's
  affine-cylinder law over `ℤ`, for every odd increment).
* The centre `-8820` reaches the fixed point `-1` at step 32 with 16 odd letters.
  The scaled centre `-8900` reaches `-81` under `T_81` with 16 odd letters.
  (`-8900/81` is the second 2-adic centre.)
* `return_first`: if `n ≥ 32` and `2^n ∣ J + 8819`, then
  `T^[n] (J - 1) = 3^(n-16) · (J+8819)/2^n - 1`.
* `return_second`: if in addition `81 ∣ J`, then
  `T^[n] (J/81 - 1) = 3^(n-20) · (J+8819)/2^n - 1`, i.e. `J'/81 - 1` with
  `J' = 3^(n-16)(J+8819)/2^n`.
* `nonmaximal_dead_end`: if `2^(n+1) ∣ J+8819` (the return is not taken at the maximal
  `n`), then `J' + 8819` is odd, so the return cannot be applied again at any `n' ≥ 32`.

This proves the parity-preservation claim of n-f56f758921 exactly. The `J(v;N,r)` formula and
the CRT pullback instance in n-01f5beb6b4 are not pinned in any note, and this file does not
claim them.
-/

namespace Cone68ReturnIdentity

/-- Generalised Collatz shortcut on `ℤ` with increment `d`. -/
def T (d : ℤ) (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (3 * z + d) / 2

/-- Number of odd letters among the first `n` steps of `z` under `T d`. -/
def oddCount (d : ℤ) : ℤ → ℕ → ℕ
  | _, 0 => 0
  | z, n + 1 => (if z % 2 = 0 then 0 else 1) + oddCount d (T d z) n

theorem T_add_two_mul {d : ℤ} (hd : d % 2 = 1) (w m : ℤ) :
    T d (w + 2 * m) = T d w + (if w % 2 = 0 then m else 3 * m) := by
  have hpar : (w + 2 * m) % 2 = w % 2 := by omega
  unfold T
  rw [hpar]
  split_ifs with h
  · omega
  · omega

/-- Terras's affine-cylinder law over `ℤ`, for every odd increment `d`. -/
theorem iterate_add_two_pow {d : ℤ} (hd : d % 2 = 1) :
    ∀ (n : ℕ) (w m : ℤ),
      (T d)^[n] (w + 2 ^ n * m) = (T d)^[n] w + 3 ^ (oddCount d w n) * m := by
  intro n
  induction n with
  | zero => intro w m; simp [oddCount]
  | succ n ih =>
    intro w m
    have e : w + 2 ^ (n + 1) * m = w + 2 * (2 ^ n * m) := by ring
    rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply, T_add_two_mul hd]
    by_cases h : w % 2 = 0
    · simp only [h, ite_true]
      rw [ih]
      simp [oddCount, h]
    · simp only [h, if_false]
      have e2 : 3 * (2 ^ n * m) = 2 ^ n * (3 * m) := by ring
      rw [e2, ih]
      simp only [oddCount, h, if_false]
      rw [pow_add]
      ring

/-- Additivity of the odd count along a split of the clock. -/
theorem oddCount_add (d : ℤ) :
    ∀ (a b : ℕ) (z : ℤ), oddCount d z (a + b) = oddCount d z a + oddCount d ((T d)^[a] z) b := by
  intro a
  induction a with
  | zero => intro b z; simp [oddCount]
  | succ a ih =>
    intro b z
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [oddCount]
    rw [ih, Function.iterate_succ_apply]
    omega

/-- `-d` is a fixed point of `T d` (odd `d`), and every step there is odd. -/
theorem T_neg_self {d : ℤ} (hd : d % 2 = 1) : T d (-d) = -d := by
  unfold T
  have : (-d) % 2 ≠ 0 := by omega
  rw [if_neg this]
  omega

theorem iterate_neg_self {d : ℤ} (hd : d % 2 = 1) (k : ℕ) : (T d)^[k] (-d) = -d :=
  Function.iterate_fixed (T_neg_self hd) k

theorem oddCount_neg_self {d : ℤ} (hd : d % 2 = 1) : ∀ k : ℕ, oddCount d (-d) k = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [oddCount]
    have : (-d) % 2 ≠ 0 := by omega
    rw [if_neg this, T_neg_self hd, ih]
    omega

/-- First centre: `-8820` reaches `-1` at clock 32 with 16 odd letters. -/
theorem centre_first : (T 1)^[32] (-8820) = -1 ∧ oddCount 1 (-8820) 32 = 16 := by
  decide +kernel

/-- Second centre, scaled by 81: `-8900` reaches `-81` under `T 81` at clock 32 with 16 odd
letters. -/
theorem centre_second : (T 81)^[32] (-8900) = -81 ∧ oddCount 81 (-8900) 32 = 16 := by
  decide +kernel

/-- From clock 32 on, the centre orbit sits at the fixed point and every letter is odd. -/
theorem centre_long {d c : ℤ} (hd : d % 2 = 1) (h32 : (T d)^[32] c = -d)
    (ho : oddCount d c 32 = 16) {n : ℕ} (hn : 32 ≤ n) :
    (T d)^[n] c = -d ∧ oddCount d c n = n - 16 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 32 + k := ⟨n - 32, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, h32, iterate_neg_self hd]
  · rw [oddCount_add, ho, h32, oddCount_neg_self hd]
    omega

/-- **Return identity, first arm.** For `n ≥ 32` and `2^n ∣ J + 8819`,
`T^[n] (J - 1) = 3^(n-16) · ((J + 8819) / 2^n) - 1`. -/
theorem return_first {n : ℕ} (hn : 32 ≤ n) {J : ℤ} (hJ : (2 : ℤ) ^ n ∣ J + 8819) :
    (T 1)^[n] (J - 1) = 3 ^ (n - 16) * ((J + 8819) / 2 ^ n) - 1 := by
  obtain ⟨m, hm⟩ := hJ
  have hpos : (2 : ℤ) ^ n ≠ 0 := by positivity
  have hdiv : (J + 8819) / 2 ^ n = m := by rw [hm]; exact Int.mul_ediv_cancel_left m hpos
  have e : J - 1 = -8820 + 2 ^ n * m := by linarith
  obtain ⟨h1, h2⟩ := centre_long (d := 1) (by norm_num) centre_first.1 centre_first.2 hn
  rw [e, iterate_add_two_pow (by norm_num), h1, h2, hdiv]
  ring

/-- Scaling: `81 · T_1 y = T_81 (81 y)`. -/
theorem scale81 (y : ℤ) : 81 * T 1 y = T 81 (81 * y) := by
  unfold T
  by_cases h : y % 2 = 0
  · have h' : (81 * y) % 2 = 0 := by omega
    rw [if_pos h, if_pos h']
    omega
  · have h' : ¬ (81 * y) % 2 = 0 := by omega
    rw [if_neg h, if_neg h']
    omega

theorem scale81_iterate : ∀ (n : ℕ) (y : ℤ), 81 * (T 1)^[n] y = (T 81)^[n] (81 * y) := by
  intro n
  induction n with
  | zero => intro y; simp
  | succ n ih =>
    intro y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, scale81]

/-- **Return identity, second arm.** For `n ≥ 32`, `81 ∣ J` and `2^n ∣ J + 8819`,
`T^[n] (J/81 - 1) = 3^(n-20) · ((J + 8819) / 2^n) - 1`, that is `J'/81 - 1` with
`J' = 3^(n-16) (J + 8819) / 2^n`. -/
theorem return_second {n : ℕ} (hn : 32 ≤ n) {J : ℤ} (h81 : (81 : ℤ) ∣ J)
    (hJ : (2 : ℤ) ^ n ∣ J + 8819) :
    (T 1)^[n] (J / 81 - 1) = 3 ^ (n - 20) * ((J + 8819) / 2 ^ n) - 1 := by
  obtain ⟨m, hm⟩ := hJ
  obtain ⟨q, hq⟩ := h81
  have hpos : (2 : ℤ) ^ n ≠ 0 := by positivity
  have hdiv : (J + 8819) / 2 ^ n = m := by rw [hm]; exact Int.mul_ediv_cancel_left m hpos
  have hq' : J / 81 = q := by rw [hq]; omega
  obtain ⟨h1, h2⟩ := centre_long (d := 81) (by norm_num) centre_second.1 centre_second.2 hn
  have key : 81 * (T 1)^[n] (q - 1) = 81 * (3 ^ (n - 20) * m - 1) := by
    rw [scale81_iterate]
    have e : 81 * (q - 1) = -8900 + 2 ^ n * m := by linarith
    rw [e, iterate_add_two_pow (by norm_num), h1, h2]
    have : (3 : ℤ) ^ (n - 16) = 81 * 3 ^ (n - 20) := by
      rw [show n - 16 = 4 + (n - 20) by omega, pow_add]; norm_num
    rw [this]; ring
  rw [hq', hdiv]
  exact mul_left_cancel₀ (by norm_num : (81 : ℤ) ≠ 0) key

/-- **No steering at a non-maximal clock.** If `2^(n+1) ∣ J + 8819`, the returned label
`J' = 3^(n-16) (J+8819)/2^n` is even and `J' + 8819` is odd, so no further return
(which needs `2^32 ∣ J' + 8819`) applies. -/
theorem nonmaximal_dead_end {n : ℕ} {J : ℤ} (hJ : (2 : ℤ) ^ (n + 1) ∣ J + 8819) :
    2 ∣ 3 ^ (n - 16) * ((J + 8819) / 2 ^ n) ∧
      ¬ (2 : ℤ) ∣ 3 ^ (n - 16) * ((J + 8819) / 2 ^ n) + 8819 := by
  obtain ⟨m, hm⟩ := hJ
  have hpos : (2 : ℤ) ^ n ≠ 0 := by positivity
  have hdiv : (J + 8819) / 2 ^ n = 2 * m := by
    rw [hm, pow_succ, mul_assoc]; exact Int.mul_ediv_cancel_left _ hpos
  rw [hdiv]
  refine ⟨⟨3 ^ (n - 16) * m, by ring⟩, ?_⟩
  rintro ⟨k, hk⟩
  have e : (3 : ℤ) ^ (n - 16) * (2 * m) = 2 * (3 ^ (n - 16) * m) := by ring
  rw [e] at hk
  omega

end Cone68ReturnIdentity
