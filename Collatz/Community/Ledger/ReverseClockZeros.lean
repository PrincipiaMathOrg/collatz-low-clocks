import Mathlib

/-!
# Reverse-clock contacts through the upper-arm rises: congruence and exact zeros

Part lean-fbba3cdb518b, the arithmetic core of kelvinleung's note n-9b596f32e0 that does not
need the menu enumeration.

* `contact_congr` : for `G = 3^(L+δ) r` and the helper first crest `2^(L+1) r = 3^(h+2) w + 1`,
  `2^(L+1) G = 3^(L+δ) + 3^(h+L+δ+2) w`, i.e. `G ≡ 3^v 2^(-L-1) mod 3^(u+2+δ)`
  (`v = L+δ`, `u = h+L`), for both shapes (`δ = 0` direct halves, `δ = 1` H O + even run).
* `mersenne_zero` : `2^b - 1 = 3^(b-1)` (written `2^(c+1) = 3^c + 1`, `b = c+1`) only for
  `b = 1, 2`.  These are the `v ≥ M` zeros `C = 0`.
* `direct_zero` : `3^L (3^b - 1) = 2^(L+1) (2^b - 1)` with `b ≥ 1` forces `(b, L) = (1, 0)`.
* `ho_zero` : `3^L (3^b - 3) = 2^(L+1) (2^b - 1)` with `b ≥ 2` forces `(b, L) = (2, 0)`
  (the note needs only even `b ≥ 4`; this covers all `b ≥ 3`).
* `first_rise_b0` : `8f - 1 = 27 (5 + 72k)` with `3 ∤ 5 + 72k`, and `3 ∤ 16f - 1`, for
  `f = 17 + 243k` (exact ternary valuations 3 and 0, so helper height `h_c ≤ 1`).
* `position_bound` : a positive `N < 2^(2b+1)` divisible by `3^ℓ` has `ℓ < 2b + 2`.

Not here: the nonzero-residual bound `< 3^ℓ 2^(4b+3)` at `b ≤ 30`, the `6b+85` class count
for `b ≥ 31`, and the summable sieve / counting bridge.
-/

namespace CollatzConjecture.ReverseClockZeros

theorem contact_congr (G L δ h r w : ℕ) (hG : G = 3^(L+δ)*r)
    (hr : 2^(L+1)*r = 3^(h+2)*w + 1) :
    2^(L+1)*G = 3^(L+δ) + 3^(h+L+δ+2)*w := by
  rw [hG]
  calc 2^(L+1)*(3^(L+δ)*r) = 3^(L+δ)*(2^(L+1)*r) := by ring
    _ = 3^(L+δ)*(3^(h+2)*w + 1) := by rw [hr]
    _ = 3^(L+δ) + 3^(h+L+δ+2)*w := by ring

theorem two_pow_lt (c : ℕ) (hc : 2 ≤ c) : 2^(c+1) < 3^c + 1 := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
    have h1 : 0 < 3^c := pow_pos (by norm_num) c
    rw [pow_succ 2 (c+1), pow_succ 3 c]
    omega

/-- `2^b - 1 = 3^(b-1)` with `b = c + 1` only for `b = 1, 2`. -/
theorem mersenne_zero (c : ℕ) (h : 2^(c+1) = 3^c + 1) : c = 0 ∨ c = 1 := by
  by_contra hc
  have := two_pow_lt c (by omega)
  omega

theorem direct_gap (b : ℕ) (hb : 2 ≤ b) : 2*(2^b - 1) < 3^b - 1 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have h1 : 0 < 2^b := pow_pos (by norm_num) b
    have h2 : 0 < 3^b := pow_pos (by norm_num) b
    rw [pow_succ 2 b, pow_succ 3 b]
    omega

theorem ho_gap (b : ℕ) (hb : 3 ≤ b) : 2*(2^b - 1) < 3^b - 3 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have h1 : 0 < 2^b := pow_pos (by norm_num) b
    have h2 : 0 < 3^b := pow_pos (by norm_num) b
    rw [pow_succ 2 b, pow_succ 3 b]
    omega

theorem two_pow_le_three_pow (L : ℕ) : 2^L ≤ 3^L := Nat.pow_le_pow_left (by norm_num) L

theorem two_pow_lt_three_pow (L : ℕ) (hL : L ≠ 0) : 2^L < 3^L :=
  Nat.pow_lt_pow_left (by norm_num) hL

/-- Key inequality: `X * (2P) < Y * Q` from `2P < Q`, `0 < X ≤ Y`. -/
theorem mul_gap {X Y P Q : ℕ} (hX : 0 < X) (hXY : X ≤ Y) (hPQ : 2*P < Q) :
    X*(2*P) < Y*Q :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hPQ hX) (Nat.mul_le_mul_right Q hXY)

/-- Direct halves, exact zero with `v < M`: only `(b, L) = (1, 0)`. -/
theorem direct_zero (b L : ℕ) (hb : 1 ≤ b) (h : 3^L*(3^b - 1) = 2^(L+1)*(2^b - 1)) :
    b = 1 ∧ L = 0 := by
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · have hb1 : b = 1 := by omega
    subst hb1
    refine ⟨rfl, ?_⟩
    by_contra hL
    have hlt := two_pow_lt_three_pow L hL
    have e : 2^(L+1)*(2^1 - 1) = 2^L*2 := by
      rw [pow_succ, show (2:ℕ)^1 - 1 = 1 by norm_num, mul_one]
    have e' : 3^L*(3^1 - 1) = 3^L*2 := by rw [show (3:ℕ)^1 - 1 = 2 by norm_num]
    rw [e, e'] at h
    omega
  · exfalso
    have g := mul_gap ((pow_pos (by norm_num : (0:ℕ) < 2) L)) (two_pow_le_three_pow L)
      (direct_gap b hb2)
    rw [pow_succ, mul_assoc] at h
    exact (ne_of_lt g).symm h

/-- H O followed by an even run, exact zero with `v < M`: only `(b, L) = (2, 0)`. -/
theorem ho_zero (b L : ℕ) (hb : 2 ≤ b) (h : 3^L*(3^b - 3) = 2^(L+1)*(2^b - 1)) :
    b = 2 ∧ L = 0 := by
  rcases Nat.lt_or_ge b 3 with hb3 | hb3
  · have hb2 : b = 2 := by omega
    subst hb2
    refine ⟨rfl, ?_⟩
    by_contra hL
    have hlt := two_pow_lt_three_pow L hL
    have e : 2^(L+1)*(2^2 - 1) = 2^L*6 := by
      rw [pow_succ, show (2:ℕ)^2 - 1 = 3 by norm_num, mul_assoc]
      norm_num
    have e' : 3^L*(3^2 - 3) = 3^L*6 := by rw [show (3:ℕ)^2 - 3 = 6 by norm_num]
    rw [e, e'] at h
    omega
  · exfalso
    have g := mul_gap ((pow_pos (by norm_num : (0:ℕ) < 2) L)) (two_pow_le_three_pow L)
      (ho_gap b hb3)
    rw [pow_succ, mul_assoc] at h
    exact (ne_of_lt g).symm h

/-- First rise, direct `b = 0`: `8f - 1` has ternary valuation exactly 3, and `16f - 1`
valuation 0, for `f = 17 + 243k`. -/
theorem first_rise_b0 (k : ℕ) :
    8*(17 + 243*k) - 1 = 27*(5 + 72*k) ∧ ¬ 3 ∣ 5 + 72*k ∧ ¬ 3 ∣ 16*(17 + 243*k) - 1 := by
  refine ⟨by omega, by omega, by omega⟩

/-- Position bound: `3^ℓ ∣ N`, `0 < N < 2^(2b+1)` give `ℓ < 2b + 2`. -/
theorem position_bound (N ℓ b : ℕ) (hN : 0 < N) (hd : 3^ℓ ∣ N) (hlt : N < 2^(2*b+1)) :
    ℓ < 2*b + 2 := by
  by_contra hge
  have h1 : 3^ℓ ≤ N := Nat.le_of_dvd hN hd
  have h2 : 3^(2*b+1) ≤ 3^ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2^(2*b+1) < 3^(2*b+1) := two_pow_lt_three_pow _ (by omega)
  omega

#print axioms contact_congr
#print axioms mersenne_zero
#print axioms direct_zero
#print axioms ho_zero
#print axioms first_rise_b0
#print axioms position_bound

end CollatzConjecture.ReverseClockZeros
