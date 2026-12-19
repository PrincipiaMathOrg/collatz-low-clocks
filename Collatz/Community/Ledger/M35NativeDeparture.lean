import Mathlib

/-!
# Literal M35 chart A: native departure refinement (n-023603c243)

`Tz` is the shortcut map on `ℤ`, `T` on `ℕ`; they agree on `ℕ` (`cast_iterate`).
* `shift`: `Tz^[k] (x + 2^k w) = Tz^[k] x + 3^(oc k x) w`.
* `entry`: with `r + 1 = 2^h m`, `T^[2] (54 r + 31) = 81·2^(h-1) m - 17` (`h ≥ 1`, `m ≥ 1`).
* `departure`: with `h - 1 = 11 n + t`, the state after `h - 1` more steps is
  `D = x_t + 81·3^(7n + a_t) m`, where `x_t = Tz^[t] (-17)`, `a_t = oc t (-17)`.
* `odd_slope`: moving `D` by `4c` moves `Tz^[2] D` by `3^(oc 2 D) c`; `refine`: for every `H` there is a
  residue `s₀` with `2^H ∣ Tz^[2] (D + 4·K·s)` exactly when `s ≡ s₀ (mod 2^H)`, for odd `K`.
* `phase_table`: `81·3^(a_t) ≤ 346·2^(t+1)` for `t < 11`; `return_bounds`: the ordinary return.
-/

namespace M35NativeDeparture

def Tz (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd states among the first `k` states from `x`. -/
def oc : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 0 then 0 else 1) + oc k (Tz x)

theorem cast_T (n : ℕ) : Tz (n : ℤ) = (T n : ℤ) := by
  unfold Tz T
  split_ifs <;> omega

theorem cast_iterate (k n : ℕ) : Tz^[k] (n : ℤ) = (T^[k] n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, cast_T, ih]

theorem step_shift (x c : ℤ) :
    Tz (x + 2 * c) = Tz x + 3 ^ (if x % 2 = 0 then 0 else 1) * c := by
  unfold Tz
  split_ifs <;> omega

theorem shift : ∀ k (x w : ℤ), Tz^[k] (x + 2 ^ k * w) = Tz^[k] x + 3 ^ (oc k x) * w := by
  intro k
  induction k with
  | zero => intro x w; simp [oc]
  | succ k ih =>
    intro x w
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show (2 : ℤ) ^ (k + 1) * w = 2 * (2 ^ k * w) by ring, step_shift, ← mul_assoc,
      mul_comm (3 ^ _ : ℤ) (2 ^ k), mul_assoc, ih, oc, pow_add]
    ring

theorem oc_add : ∀ a b (x : ℤ), oc (a + b) x = oc a x + oc b (Tz^[a] x) := by
  intro a
  induction a with
  | zero => intro b x; simp [oc]
  | succ a ih =>
    intro b x
    rw [show a + 1 + b = (a + b) + 1 by omega, oc, oc, ih, Function.iterate_succ_apply]
    ring

theorem cycle : Tz^[11] (-17) = -17 ∧ oc 11 (-17) = 7 := by decide +kernel

theorem periodic (n t : ℕ) :
    Tz^[11 * n + t] (-17) = Tz^[t] (-17) ∧ oc (11 * n + t) (-17) = 7 * n + oc t (-17) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 11 * (n + 1) + t = 11 + (11 * n + t) := by ring
    rw [e, oc_add, cycle.1, cycle.2, ih.2, add_comm 11, Function.iterate_add_apply, cycle.1, ih.1]
    exact ⟨rfl, by ring⟩

/-- The two entry steps from `X = 54 r + 31`. -/
theorem entry (h m : ℕ) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    T^[2] (54 * (2 ^ h * m - 1) + 31) = 81 * 2 ^ (h - 1) * m - 17 := by
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hp : 1 ≤ 2 ^ g * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [show 2 ^ (g + 1) * m = 2 * (2 ^ g * m) by ring, mul_assoc 81]
  generalize 2 ^ g * m = c at hp ⊢
  have h1 : T (54 * (2 * c - 1) + 31) = 162 * c - 34 := by unfold T; split_ifs <;> omega
  have h2 : T (162 * c - 34) = 81 * c - 17 := by unfold T; split_ifs <;> omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2]

/-- The exact signed departure after the `-17` run. -/
theorem departure (n t m : ℕ) :
    Tz^[11 * n + t] (81 * 2 ^ (11 * n + t) * (m : ℤ) - 17) =
      Tz^[t] (-17) + 81 * 3 ^ (7 * n + oc t (-17)) * m := by
  have := shift (11 * n + t) (-17) (81 * m)
  rw [show (-17 : ℤ) + 2 ^ (11 * n + t) * (81 * m) = 81 * 2 ^ (11 * n + t) * m - 17 by ring]
    at this
  rw [this, (periodic n t).1, (periodic n t).2]
  ring

/-- Odd slope: moving `D` by `4c` moves `Tz^[2] D` by `3^(oc 2 D) c`. -/
theorem odd_slope (D c : ℤ) : Tz^[2] (D + 4 * c) = Tz^[2] D + 3 ^ (oc 2 D) * c := by
  have := shift 2 D c
  simpa using this

/-- One refinement class: for odd `K` (here `K = 81·3^E`) and any `H` there is `s₀` with
`2^H ∣ Tz^[2] (D + 4 K s)` for every `s ≡ s₀ (mod 2^H)`. -/
theorem refine (D : ℤ) (E H : ℕ) :
    ∃ s₀ : ℤ, ∀ s : ℤ, s ≡ s₀ [ZMOD 2 ^ H] →
      (2 : ℤ) ^ H ∣ Tz^[2] (D + 4 * (81 * 3 ^ E * s)) := by
  have hcop : IsCoprime ((3 : ℤ) ^ (oc 2 D + 4 + E)) (2 ^ H) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨-(Tz^[2] D) * u, fun s hs => ?_⟩
  rw [odd_slope]
  have e : Tz^[2] D + 3 ^ oc 2 D * (81 * 3 ^ E * s) =
      Tz^[2] D + 3 ^ (oc 2 D + 4 + E) * s := by ring
  rw [e]
  obtain ⟨q, hq⟩ := (Int.ModEq.dvd hs.symm)
  have hs' : s = -(Tz^[2] D) * u + 2 ^ H * q := by linarith
  rw [hs']
  refine ⟨(Tz^[2] D) * v + 3 ^ (oc 2 D + 4 + E) * q, ?_⟩
  have : u * 3 ^ (oc 2 D + 4 + E) = 1 - v * 2 ^ H := by linarith
  linear_combination (-(Tz^[2] D)) * this

/-- The phase table: `81·3^(a_t) ≤ 346·2^(t+1)` for every phase `t < 11`, and `x_t < 0`. -/
theorem phase_table : ∀ t : Fin 11,
    81 * 3 ^ (oc t.val (-17)) ≤ 346 * 2 ^ (t.val + 1) ∧ Tz^[t.val] (-17) < 0 := by
  decide +kernel

/-- `T^[2] z ≤ (9z + 5)/4` in the form `4·T^[2] z ≤ 9z + 5`. -/
theorem two_step_le (z : ℕ) : 4 * T^[2] z ≤ 9 * z + 5 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  unfold T
  split_ifs <;> omega

/-- The ordinary return bound: if `2^H y = T^[2] D`, `2048·D < 346·2^H·(r+1)` and `r ≥ 1`,
then `y < r`. -/
theorem return_lt {D y r H : ℕ} (hy : 2 ^ H * y = T^[2] D)
    (hD : 2048 * D < 346 * 2 ^ H * (r + 1)) (hH : 2048 ≤ 2 ^ H) (hr : 1 ≤ r) : y < r := by
  have h4 := two_step_le D
  rw [← hy] at h4
  -- 8192·2^H·y ≤ 2048(9D+5) < 3114·2^H(r+1) + 10240
  have : 8192 * (2 ^ H * y) < 3114 * 2 ^ H * (r + 1) + 10240 := by nlinarith
  by_contra hc
  push Not at hc
  have : 8192 * (2 ^ H * r) ≤ 8192 * (2 ^ H * y) := by
    apply Nat.mul_le_mul_left; exact Nat.mul_le_mul_left _ hc
  nlinarith

/-- The departure bound `2048·D < 346·2^H·(r+1)` from the phase table and `2048·3^(7n) ≤ 2^H·2^(11n)`. -/
theorem departure_lt {n t m H : ℕ} {D : ℤ} (ht : t < 11) (hm : 1 ≤ m)
    (hD : D = Tz^[t] (-17) + 81 * 3 ^ (7 * n + oc t (-17)) * m)
    (hH : 2048 * 3 ^ (7 * n) ≤ 2 ^ H * 2 ^ (11 * n)) :
    2048 * D < 346 * 2 ^ H * (2 ^ (11 * n + t + 1) * m) := by
  obtain ⟨tab, neg⟩ := phase_table ⟨t, ht⟩
  have tabZ : (81 : ℤ) * 3 ^ (oc t (-17)) ≤ 346 * 2 ^ (t + 1) := by exact_mod_cast tab
  have hHZ : (2048 : ℤ) * 3 ^ (7 * n) ≤ 2 ^ H * 2 ^ (11 * n) := by exact_mod_cast hH
  have hmZ : (1 : ℤ) ≤ m := by exact_mod_cast hm
  rw [hD]
  have key : 2048 * (81 * 3 ^ (7 * n + oc t (-17)) * (m : ℤ)) ≤
      346 * 2 ^ H * (2 ^ (11 * n + t + 1) * m) := by
    have e1 : (2048 : ℤ) * (81 * 3 ^ (7 * n + oc t (-17)) * m) =
        (2048 * 3 ^ (7 * n)) * (81 * 3 ^ (oc t (-17))) * m := by rw [pow_add]; ring
    have e2 : (346 : ℤ) * 2 ^ H * (2 ^ (11 * n + t + 1) * m) =
        (2 ^ H * 2 ^ (11 * n)) * (346 * 2 ^ (t + 1)) * m := by
      rw [show 11 * n + t + 1 = 11 * n + (t + 1) by ring, pow_add]; ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul hHZ tabZ (by positivity) (by positivity)
  linarith

end M35NativeDeparture

#print axioms M35NativeDeparture.departure
#print axioms M35NativeDeparture.refine
#print axioms M35NativeDeparture.return_lt
#print axioms M35NativeDeparture.departure_lt
#print axioms M35NativeDeparture.entry
