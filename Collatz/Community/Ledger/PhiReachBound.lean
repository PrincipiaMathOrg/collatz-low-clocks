import Collatz.Community.Ledger.ShadowClockFArithmetic

/-!
# `Φ(x) = 2^{A(x)} x ≥ 1` and the donor bound (n-8c34bb6bf9)

`T = shortcutStep`, `o = odd t x` odd steps, `e = t - o` even steps, `A = o - e`.

* `reach_bound`: if `T^t x = 1` then `2^t ≤ 4^o x`, i.e. `2^{A(x)} x ≥ 1`
  (no minimality needed). So `A(C) = -A0` forces `C ≥ 2^{A0}`.
* `donor_bound`: if `C ≡ 424 [MOD 576]` and `T^t C = 1` then `4·2^t ≤ 4^o (3C + 8)`,
  i.e. `C ≥ (2^{A0+2} - 8)/3` when `A(C) = -A0` (first odd step at `C/8`).
* `donor_parities`, `partner_parities`, `partner_mod`: for `C ≡ 40 [MOD 64]` the odd steps
  among `i < 6` are exactly `{3}`; `9C - 1 ≡ 39 [MOD 64]`, whose odd steps among `i < 6`
  are exactly `{0,1,2,4,5}`.

Not proved here: the word-constant congruence `K_{w'} - (9K_w + 3^o) ≡ 32·3^{o-6} [MOD 64]`
and the resulting gadget obstruction.
-/

namespace CollatzConjecture.PhiReachBound

open ShadowClockFArithmetic (odd)

theorem step_even {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  unfold shortcutStep; rw [if_pos (Nat.even_iff.mpr h)]

theorem step_odd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  unfold shortcutStep; rw [if_neg (Nat.not_even_iff.mpr h)]

theorem reach_bound (t : ℕ) : ∀ x, shortcutStep^[t] x = 1 → 2 ^ t ≤ 4 ^ odd t x * x := by
  induction t with
  | zero =>
    intro x h
    simp only [Function.iterate_zero, id] at h
    subst h; simp [odd]
  | succ t ih =>
    intro x h
    have hy := ih (shortcutStep x) (by rw [← Function.iterate_succ_apply]; exact h)
    rw [odd.eq_2]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · rw [step_even hx] at hy ⊢
      rw [hx, zero_add]
      have e : x = 2 * (x / 2) := by omega
      generalize odd t (x / 2) = o at hy ⊢
      generalize x / 2 = y at hy e
      subst e
      rw [pow_succ]
      nlinarith [hy]
    · rw [step_odd hx] at hy ⊢
      rw [hx]
      have e : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      generalize odd t ((3 * x + 1) / 2) = o at hy ⊢
      generalize (3 * x + 1) / 2 = y at hy e
      have h3 := Nat.mul_le_mul_left (4 ^ o) (show 3 * x + 1 ≤ 4 * x by omega)
      have h4 : 4 ^ o * (2 * y) = 4 ^ o * (3 * x + 1) := by rw [e]
      rw [pow_succ, pow_add, pow_one]
      nlinarith [hy, h3, h4]

theorem halve_iter (k : ℕ) : ∀ y, shortcutStep^[k] (2 ^ k * y) = y := by
  induction k with
  | zero => intro y; simp
  | succ k ih =>
    intro y
    have he : Even (2 ^ (k + 1) * y) := ⟨2 ^ k * y, by ring⟩
    have hT : shortcutStep (2 ^ (k + 1) * y) = 2 ^ k * y := by
      unfold shortcutStep
      rw [if_pos he, show 2 ^ (k + 1) * y = 2 * (2 ^ k * y) by ring]
      omega
    rw [Function.iterate_succ_apply, hT, ih]

theorem donor_bound {t C : ℕ} (hC : C % 576 = 424) (h : shortcutStep^[t] C = 1) :
    4 * 2 ^ t ≤ 4 ^ odd t C * (3 * C + 8) := by
  obtain ⟨c, rfl⟩ : ∃ c, C = 8 * c := ⟨C / 8, by omega⟩
  have hc : c % 72 = 53 := by omega
  have h1 : shortcutStep (8 * c) = 4 * c := by rw [step_even (x := 8 * c) (by omega)]; omega
  have h2 : shortcutStep (4 * c) = 2 * c := by rw [step_even (x := 4 * c) (by omega)]; omega
  have h3 : shortcutStep (2 * c) = c := by rw [step_even (x := 2 * c) (by omega)]; omega
  have h4 : shortcutStep c = (3 * c + 1) / 2 := step_odd (x := c) (by omega)
  have ht : 4 ≤ t := by
    by_contra hlt
    have ht3 : t ≤ 3 := by omega
    have key := halve_iter t (2 ^ (3 - t) * c)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' ht3,
      show (2 : ℕ) ^ 3 * c = 8 * c by norm_num, h] at key
    have := Nat.le_of_dvd one_pos (Dvd.intro_left _ key.symm)
    omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 + 1 + 1 + 1 := ⟨t - 4, by omega⟩
  simp only [Function.iterate_succ_apply, h1, h2, h3, h4] at h
  have hy := reach_bound s _ h
  have hodd : odd (s + 1 + 1 + 1 + 1) (8 * c) = 1 + odd s ((3 * c + 1) / 2) := by
    rw [odd.eq_2, odd.eq_2, odd.eq_2, odd.eq_2, h1, h2, h3, h4]
    omega
  rw [hodd]
  have e : 2 * ((3 * c + 1) / 2) = 3 * c + 1 := by omega
  generalize odd s ((3 * c + 1) / 2) = o at hy ⊢
  generalize (3 * c + 1) / 2 = y at hy e
  have h5 : 4 ^ o * (2 * y) = 4 ^ o * (3 * c + 1) := by rw [e]
  have hp : 2 ^ (s + 1 + 1 + 1 + 1) = 16 * 2 ^ s := by ring
  have hq : 4 ^ (1 + o) = 4 * 4 ^ o := by ring
  rw [hp, hq]
  nlinarith [hy, h5]
theorem donor_parities {x : ℕ} (h : x % 64 = 40) :
    x % 2 = 0 ∧ shortcutStep^[1] x % 2 = 0 ∧ shortcutStep^[2] x % 2 = 0 ∧ shortcutStep^[3] x % 2 = 1 ∧
      shortcutStep^[4] x % 2 = 0 ∧ shortcutStep^[5] x % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 64 * k + 40 := ⟨x / 64, by omega⟩
  have h1 : shortcutStep^[1] (64 * k + 40) = 32 * k + 20 := by
    rw [Function.iterate_one, step_even (x := 64 * k + 40) (by omega)]; omega
  have h2 : shortcutStep^[2] (64 * k + 40) = 16 * k + 10 := by
    rw [Function.iterate_succ_apply', h1, step_even (x := 32 * k + 20) (by omega)]; omega
  have h3 : shortcutStep^[3] (64 * k + 40) = 8 * k + 5 := by
    rw [Function.iterate_succ_apply', h2, step_even (x := 16 * k + 10) (by omega)]; omega
  have h4 : shortcutStep^[4] (64 * k + 40) = 12 * k + 8 := by
    rw [Function.iterate_succ_apply', h3, step_odd (x := 8 * k + 5) (by omega)]; omega
  have h5 : shortcutStep^[5] (64 * k + 40) = 6 * k + 4 := by
    rw [Function.iterate_succ_apply', h4, step_even (x := 12 * k + 8) (by omega)]; omega
  rw [h1, h2, h3, h4, h5]
  omega

theorem partner_parities {x : ℕ} (h : x % 64 = 39) :
    x % 2 = 1 ∧ shortcutStep^[1] x % 2 = 1 ∧ shortcutStep^[2] x % 2 = 1 ∧ shortcutStep^[3] x % 2 = 0 ∧
      shortcutStep^[4] x % 2 = 1 ∧ shortcutStep^[5] x % 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 64 * k + 39 := ⟨x / 64, by omega⟩
  have h1 : shortcutStep^[1] (64 * k + 39) = 96 * k + 59 := by
    rw [Function.iterate_one, step_odd (x := 64 * k + 39) (by omega)]; omega
  have h2 : shortcutStep^[2] (64 * k + 39) = 144 * k + 89 := by
    rw [Function.iterate_succ_apply', h1, step_odd (x := 96 * k + 59) (by omega)]; omega
  have h3 : shortcutStep^[3] (64 * k + 39) = 216 * k + 134 := by
    rw [Function.iterate_succ_apply', h2, step_odd (x := 144 * k + 89) (by omega)]; omega
  have h4 : shortcutStep^[4] (64 * k + 39) = 108 * k + 67 := by
    rw [Function.iterate_succ_apply', h3, step_even (x := 216 * k + 134) (by omega)]; omega
  have h5 : shortcutStep^[5] (64 * k + 39) = 162 * k + 101 := by
    rw [Function.iterate_succ_apply', h4, step_odd (x := 108 * k + 67) (by omega)]; omega
  rw [h1, h2, h3, h4, h5]
  omega

theorem partner_mod {C : ℕ} (h : C % 64 = 40) : (9 * C - 1) % 64 = 39 := by omega

end CollatzConjecture.PhiReachBound
