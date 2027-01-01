import Collatz.Ledger.MixedResiduesMore

/-!
# The mirror lemma (short-int Lemma 2.2; critic-98 item 2 CONFIRMED)

For the shortcut map `T` (`CollatzConjecture.shortcutStep`), `N = 2^n − m'` with
`1 ≤ m' < 2^n` and every `t ≤ n`: `m' · T^t(N) ≥ N`, i.e. `T^t(N) ≥ N / m'`.

Proof (critic-98 §2).
* `affine_pair`: if `2^t ∣ y − x` then there are `a, C` with `C ≥ 0` and
  `2^t T^t x = 3^a x + C`, `2^t T^t y = 3^a y + C` (the same `a, C` for both).
* `iterate_neg`: on ℤ, negative integers stay `≤ −1`.
* `N ≡ −m' (mod 2^n)`, so `−3^a m' + C ≤ −2^t`, hence `3^a m' ≥ 2^t`, and
  `m' 2^t T^t N = 3^a m' N + C m' ≥ 2^t N`.

Only the file's own `Tz` is unfolded; `shortcutStep` is reached through `show`.
-/

namespace CollatzConjecture.MirrorLemma

open Function

/-- The shortcut map on ℤ: `x/2` for even `x`, `(3x+1)/2` for odd `x`. -/
def Tz (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem Tz_even {x : ℤ} (h : x % 2 = 0) : 2 * Tz x = x := by
  unfold Tz; split_ifs; omega

theorem Tz_odd {x : ℤ} (h : x % 2 = 1) : 2 * Tz x = 3 * x + 1 := by
  unfold Tz; split_ifs <;> omega

/-- `shortcutStep` is `Tz` on the natural numbers. -/
theorem cast_shortcutStep (n : ℕ) : ((shortcutStep n : ℕ) : ℤ) = Tz n := by
  show ((if Even n then n / 2 else (3 * n + 1) / 2 : ℕ) : ℤ) = Tz n
  unfold Tz
  rcases Nat.even_or_odd n with h | h
  · have : n % 2 = 0 := Nat.even_iff.1 h
    have h' : (n : ℤ) % 2 = 0 := by omega
    split_ifs; omega
  · have : n % 2 = 1 := Nat.odd_iff.1 h
    have h' : ¬ (n : ℤ) % 2 = 0 := by omega
    split_ifs with h1 <;> first | omega | exact absurd h1 (Nat.not_even_iff_odd.2 h)

theorem cast_iterate (t n : ℕ) : ((shortcutStep^[t] n : ℕ) : ℤ) = Tz^[t] (n : ℤ) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply, iterate_succ_apply, ih, cast_shortcutStep]

/-- **Affine form, shared by congruent starts.** If `2^t ∣ y − x`, then
`2^t T^t x = 3^a x + C` and `2^t T^t y = 3^a y + C` with the same `a` and the same `C ≥ 0`. -/
theorem affine_pair (t : ℕ) : ∀ x y : ℤ, (2 : ℤ) ^ t ∣ y - x →
    ∃ a : ℕ, ∃ C : ℤ, 0 ≤ C ∧ 2 ^ t * Tz^[t] x = 3 ^ a * x + C ∧
      2 ^ t * Tz^[t] y = 3 ^ a * y + C := by
  induction t with
  | zero => intro x y _; exact ⟨0, 0, le_rfl, by simp, by simp⟩
  | succ t ih =>
    intro x y hd
    obtain ⟨k, hk⟩ := hd
    have hpar : x % 2 = y % 2 := by
      have : y - x = 2 * (2 ^ t * k) := by rw [hk, pow_succ]; ring
      omega
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · have hy : y % 2 = 0 := by omega
      have h1 := Tz_even hx; have h2 := Tz_even hy
      have hd' : (2 : ℤ) ^ t ∣ Tz y - Tz x := ⟨k, by
        have : 2 * (Tz y - Tz x) = 2 * (2 ^ t * k) := by
          rw [mul_sub, h1, h2, hk, pow_succ]; ring
        linarith⟩
      obtain ⟨a, C, hC, hx', hy'⟩ := ih (Tz x) (Tz y) hd'
      refine ⟨a, 2 * C, by linarith, ?_, ?_⟩
      · rw [iterate_succ_apply, pow_succ, mul_comm (2 ^ t : ℤ) 2, mul_assoc, hx']
        linear_combination (3 : ℤ) ^ a * h1
      · rw [iterate_succ_apply, pow_succ, mul_comm (2 ^ t : ℤ) 2, mul_assoc, hy']
        linear_combination (3 : ℤ) ^ a * h2
    · have hy : y % 2 = 1 := by omega
      have h1 := Tz_odd hx; have h2 := Tz_odd hy
      have hd' : (2 : ℤ) ^ t ∣ Tz y - Tz x := ⟨3 * k, by
        have : 2 * (Tz y - Tz x) = 2 * (2 ^ t * (3 * k)) := by
          rw [mul_sub, h1, h2]
          have : y - x = 2 ^ (t + 1) * k := hk
          rw [pow_succ] at this; linarith
        linarith⟩
      obtain ⟨a, C, hC, hx', hy'⟩ := ih (Tz x) (Tz y) hd'
      refine ⟨a + 1, 3 ^ a + 2 * C, by positivity, ?_, ?_⟩
      · rw [iterate_succ_apply, pow_succ, mul_comm (2 ^ t : ℤ) 2, mul_assoc, hx']
        linear_combination (3 : ℤ) ^ a * h1
      · rw [iterate_succ_apply, pow_succ, mul_comm (2 ^ t : ℤ) 2, mul_assoc, hy']
        linear_combination (3 : ℤ) ^ a * h2

/-- Negative integers stay negative under `Tz`. -/
theorem Tz_neg {x : ℤ} (h : x ≤ -1) : Tz x ≤ -1 := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · have := Tz_even hx; omega
  · have := Tz_odd hx; omega

theorem iterate_neg (t : ℕ) {x : ℤ} (h : x ≤ -1) : Tz^[t] x ≤ -1 := by
  induction t generalizing x with
  | zero => exact h
  | succ t ih => rw [iterate_succ_apply]; exact ih (Tz_neg h)

/-- **Mirror lemma on ℤ.** For `N = 2^n − m'` with `1 ≤ m'` and `t ≤ n`: `m' · T^t N ≥ N`
(`N ≥ 0` is all that is used of `m' < 2^n`). -/
theorem mirror_int {n t : ℕ} {m N : ℤ} (hm : 1 ≤ m) (hN : 0 ≤ N) (hNm : N + m = 2 ^ n)
    (ht : t ≤ n) : N ≤ m * Tz^[t] N := by
  have hd : (2 : ℤ) ^ t ∣ N - (-m) := by
    rw [sub_neg_eq_add, hNm]; exact pow_dvd_pow 2 ht
  obtain ⟨a, C, hC, hx, hy⟩ := affine_pair t (-m) N hd
  have hneg := iterate_neg t (x := -m) (by linarith)
  have h2 : (0 : ℤ) < 2 ^ t := by positivity
  have key : (2 : ℤ) ^ t ≤ 3 ^ a * m := by nlinarith
  have h3 : (2 : ℤ) ^ t * N ≤ 2 ^ t * (m * Tz^[t] N) := by
    have : 2 ^ t * (m * Tz^[t] N) = (3 ^ a * m) * N + C * m := by linear_combination m * hy
    rw [this]; nlinarith
  exact le_of_mul_le_mul_left h3 h2

/-- **Mirror lemma** (short-int Lemma 2.2, critic-98): for the shortcut map, `1 ≤ m' < 2^n`,
`N = 2^n − m'` and every `t ≤ n`, `N ≤ m' · T^t(N)`. -/
theorem mirror {n m t : ℕ} (hm : 1 ≤ m) (hmn : m < 2 ^ n) (ht : t ≤ n) :
    2 ^ n - m ≤ m * shortcutStep^[t] (2 ^ n - m) := by
  have h := mirror_int (n := n) (t := t) (m := (m : ℤ)) (N := ((2 ^ n - m : ℕ) : ℤ))
    (by exact_mod_cast hm) (by positivity) (by push_cast [hmn.le]; ring) ht
  rw [← cast_iterate] at h
  exact_mod_cast h

/-- Real form: `T^t(N) ≥ N / m'`. -/
theorem mirror_div {n m t : ℕ} (hm : 1 ≤ m) (hmn : m < 2 ^ n) (ht : t ≤ n) :
    ((2 ^ n - m : ℕ) : ℝ) / m ≤ (shortcutStep^[t] (2 ^ n - m) : ℕ) := by
  have h := mirror hm hmn ht
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm']
  have : ((2 ^ n - m : ℕ) : ℝ) ≤ ((m * shortcutStep^[t] (2 ^ n - m) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this; linarith

/-- Pure halving: `T^t(2^t q) = q`. -/
theorem iterate_two_pow_mul (t q : ℕ) : shortcutStep^[t] (2 ^ t * q) = q := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply]
    have : shortcutStep (2 ^ (t + 1) * q) = 2 ^ t * q := by
      show (if Even (2 ^ (t + 1) * q) then 2 ^ (t + 1) * q / 2
        else (3 * (2 ^ (t + 1) * q) + 1) / 2) = _
      have he : Even (2 ^ (t + 1) * q) := ⟨2 ^ t * q, by ring⟩
      split_ifs
      rw [show 2 ^ (t + 1) * q = 2 * (2 ^ t * q) by ring]; omega
    rw [this, ih]

/-- Equality case at `m' = 2^t`: the bound is attained, `2^t · T^t(2^n − 2^t) = 2^n − 2^t`. -/
theorem mirror_eq {n t : ℕ} (ht : t ≤ n) :
    2 ^ t * shortcutStep^[t] (2 ^ n - 2 ^ t) = 2 ^ n - 2 ^ t := by
  have hdiv : 2 ^ n - 2 ^ t = 2 ^ t * (2 ^ (n - t) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' ht]
  rw [hdiv, iterate_two_pow_mul]

end CollatzConjecture.MirrorLemma
