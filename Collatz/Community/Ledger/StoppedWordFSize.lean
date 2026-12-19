import Mathlib

/-!
# Size bounds for `F = ∑_{r<s} 3^{s-1-r} 2^{e_r}` on stopped words (think-5e71de7fe944)

* `F_ge`: if `r ≤ e_r` for `r < s`, then `3^s ≤ F + 2^s`, i.e. `F ≥ 3^s - 2^s`.
* `F_mod_four`: if `e_0 = 0`, `e_1 = 1` and `e_r ≥ 2` for `r ≥ 2`, then
  `F ≡ 3^{s-1} + 2·3^{s-2} (mod 4)`.
* `F_upper`: if `e_0 = 0`, `e_{r+1} ≥ e_r + 1` and `2^{e_r} ≤ 3^r` for `r ≤ s`, then
  `7 F ≤ 3^{s-1} (6 s + 3)`. The proof uses the potential `x_r + (3/7)(x_{r+1} - x_r)`
  with `x_r = 2^{e_r}/3^r` and the pair inequality `4 x_r + 3 x_{r+1} ≤ 6`.
-/

namespace StoppedWordFSize

open Finset

/-- `F s e = ∑_{r<s} 3^{s-1-r} 2^{e_r}`. -/
def F (s : ℕ) (e : ℕ → ℕ) : ℕ := ∑ r ∈ range s, 3 ^ (s - 1 - r) * 2 ^ e r

theorem geom (s : ℕ) : ∑ r ∈ range s, 3 ^ (s - 1 - r) * 2 ^ r + 2 ^ s = 3 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ r ∈ range s, 3 ^ (s + 1 - 1 - r) * 2 ^ r
        = 3 * ∑ r ∈ range s, 3 ^ (s - 1 - r) * 2 ^ r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' := Finset.mem_range.mp hr
      have e1 : s + 1 - 1 - r = (s - 1 - r) + 1 := by omega
      rw [e1, pow_succ]
      ring
    rw [h, show s + 1 - 1 - s = 0 by omega, pow_zero, one_mul, pow_succ, pow_succ, ← ih]
    ring

theorem F_ge (s : ℕ) (e : ℕ → ℕ) (he : ∀ r, r < s → r ≤ e r) : 3 ^ s ≤ F s e + 2 ^ s := by
  rw [← geom s]
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro r hr
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (he r (Finset.mem_range.mp hr)))

theorem F_mod_four (t : ℕ) (e : ℕ → ℕ) (h0 : e 0 = 0) (h1 : e 1 = 1)
    (h2 : ∀ r, 2 ≤ r → r < t + 2 → 2 ≤ e r) :
    F (t + 2) e % 4 = (3 ^ (t + 1) + 2 * 3 ^ t) % 4 := by
  unfold F
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h4 : 4 ∣ ∑ r ∈ range t, 3 ^ (t + 2 - 1 - (r + 1 + 1)) * 2 ^ e (r + 1 + 1) := by
    apply Finset.dvd_sum
    intro r hr
    have hr' := Finset.mem_range.mp hr
    apply Dvd.dvd.mul_left
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_dvd_pow 2 (h2 (r + 1 + 1) (by omega) (by omega))
  obtain ⟨k, hk⟩ := h4
  rw [hk, h0, h1, show t + 2 - 1 - (0 + 1) = t by omega, show t + 2 - 1 - 0 = t + 1 by omega]
  omega

theorem pair_step (s : ℕ) (x : ℕ → ℝ) (h1 : ∀ r, r ≤ s → x r ≤ 1)
    (hstep : ∀ r, r < s → x (r + 1) = 2 / 3 * x r ∨ 4 / 3 * x r ≤ x (r + 1)) :
    ∀ n, n ≤ s → ∑ r ∈ range n, x r ≤ 6 * n / 7 + 3 / 7 * (x 0 - x n) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ]
    have ih' := ih (by omega)
    have a1 := h1 n (by omega)
    have a2 := h1 (n + 1) hn
    push_cast
    rcases hstep n (by omega) with h | h
    · rw [h] at a2 ⊢; linarith
    · linarith

theorem F_upper (s : ℕ) (e : ℕ → ℕ) (h0 : e 0 = 0)
    (hinc : ∀ r, r < s → e r + 1 ≤ e (r + 1)) (hstop : ∀ r, r ≤ s → 2 ^ e r ≤ 3 ^ r) :
    7 * F s e ≤ 3 ^ (s - 1) * (6 * s + 3) := by
  set x : ℕ → ℝ := fun r => (2 : ℝ) ^ e r / 3 ^ r with hx
  have hxnn : ∀ r, 0 ≤ x r := fun r => by positivity
  have hx1 : ∀ r, r ≤ s → x r ≤ 1 := by
    intro r hr
    rw [hx, div_le_one (by positivity)]
    exact_mod_cast hstop r hr
  have hstep : ∀ r, r < s → x (r + 1) = 2 / 3 * x r ∨ 4 / 3 * x r ≤ x (r + 1) := by
    intro r hr
    obtain ⟨d, hd⟩ : ∃ d, e (r + 1) = e r + 1 + d := ⟨e (r + 1) - e r - 1, by
      have := hinc r hr; omega⟩
    have hxr : x (r + 1) = x r * (2 * 2 ^ d / 3) := by
      simp only [hx]
      rw [hd, pow_add, pow_add, pow_succ]
      field_simp
      ring
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · left; rw [hxr, hd0]; ring
    · right
      have h2d : (2 : ℝ) ^ 1 ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd0
      rw [hxr]
      nlinarith [hxnn r]
  have hsum := pair_step s x hx1 hstep s le_rfl
  have hx0 : x 0 = 1 := by simp [hx, h0]
  have hsum' : ∑ r ∈ range s, x r ≤ (6 * s + 3) / 7 := by
    have := hxnn s
    rw [hx0] at hsum
    linarith
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; simp [F]
  have hterm : ∀ r ∈ range s, ((3 ^ (s - 1 - r) * 2 ^ e r : ℕ) : ℝ) = 3 ^ (s - 1) * x r := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have e1 : (3 : ℝ) ^ (s - 1) = 3 ^ (s - 1 - r) * 3 ^ r := by
      rw [← pow_add]; congr 1; omega
    push_cast
    rw [e1, hx]
    field_simp
  have hF : (F s e : ℝ) = 3 ^ (s - 1) * ∑ r ∈ range s, x r := by
    unfold F
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have := hterm r hr
    push_cast at this
    exact this
  have hreal : (7 * F s e : ℝ) ≤ 3 ^ (s - 1) * (6 * s + 3) := by
    rw [hF]
    have hp : (0 : ℝ) < 3 ^ (s - 1) := by positivity
    have := mul_le_mul_of_nonneg_left hsum' hp.le
    linarith
  exact_mod_cast hreal

end StoppedWordFSize
