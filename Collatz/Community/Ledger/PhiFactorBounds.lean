import Collatz.Community.Ledger.ShadowSlopeBridge
import Collatz.Community.Ledger.GuardedGapChildBounds

/-!
# Φ factor bounds, word rigidity and the sharp family `A0 ≡ 11 (mod 18)`

`T = shortcutStep`, `o = odd t x` is the number of odd steps among the first `t`, and
`Φ(x) = 2^(o - e) x = 4^o x / 2^t` with `e = t - o`, for `x` reaching `1` at time `t`.

1. `phi_lower`: if `t` is the first time with `T^t x = 1`, then `6^o · 2^t ≤ 20^o · x`, i.e.
   `(6/5)^o ≤ Φ(x)`. Each odd step from `x_i ≥ 3` contributes `4x_i/(3x_i+1) ≥ 6/5`.
   `phi_upper`: `3^o · x ≤ 2^t`, i.e. `Φ(x) ≤ (4/3)^o`. Strictness fails when `o = 0`
   (`x = 2^k` has `Φ = 1`), so only `≤` is stated.
2. `word_determines`: two starting points with the same parity word of length `t` and
   `T^t = 1` are equal.
3. `family_mod`, `family_orbit`: for `A0 = 11 + 18q` and `C = (2^(A0+2) − 8)/3`, we have
   `C ≡ 424 (mod 576)`, `T^(A0+2) C = 1` and exactly one odd step, so `A(C) = 1 − (A0+1) = −A0`.
   Minimality of the hitting time is not stated for this family.
-/

namespace CollatzConjecture.PhiFactorBounds

open ShadowClockFArithmetic (odd)

theorem phi_lower (t : ℕ) : ∀ x, shortcutStep^[t] x = 1 → (∀ i < t, shortcutStep^[i] x ≠ 1) →
    6 ^ odd t x * 2 ^ t ≤ 20 ^ odd t x * x := by
  induction t with
  | zero =>
    intro x h _
    simp only [Function.iterate_zero, id] at h
    subst h; simp [odd]
  | succ t ih =>
    intro x h hmin
    have hx1 : x ≠ 1 := by simpa using hmin 0 (by omega)
    have hy := ih (shortcutStep x) (by rw [← Function.iterate_succ_apply]; exact h)
      (fun i hi => by
        have := hmin (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
    rw [odd.eq_2]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hT : shortcutStep x = x / 2 := by
        unfold shortcutStep; rw [if_pos (Nat.even_iff.mpr hx)]
      rw [hT] at hy ⊢
      rw [hx, zero_add]
      have e : x = 2 * (x / 2) := by omega
      generalize odd t (x / 2) = o at hy ⊢
      generalize x / 2 = y at hy e
      subst e
      rw [pow_succ]
      nlinarith [hy]
    · have hT : shortcutStep x = (3 * x + 1) / 2 := by
        unfold shortcutStep; rw [if_neg (Nat.not_even_iff.mpr hx)]
      rw [hT] at hy ⊢
      rw [hx]
      have hx3 : 3 ≤ x := by omega
      have e : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      generalize odd t ((3 * x + 1) / 2) = o at hy ⊢
      generalize (3 * x + 1) / 2 = y at hy e
      have h3 := Nat.mul_le_mul_left (20 ^ o) (show 18 * x + 6 ≤ 20 * x by omega)
      have h4 : 20 ^ o * (2 * y) = 20 ^ o * (3 * x + 1) := by rw [e]
      rw [pow_succ, pow_add, pow_add, pow_one, pow_one]
      nlinarith [hy, h3, h4]

theorem phi_upper {t x : ℕ} (h : shortcutStep^[t] x = 1) : 3 ^ odd t x * x ≤ 2 ^ t := by
  have := ShadowSlopeBridge.affine_slope t x
  rw [h, mul_one, ShadowSlopeBridge.slope_eq] at this
  rw [this]
  exact Nat.le_add_right _ _

/-- The parity word of length `t` together with `T^t C = 1` determines `C`. -/
theorem word_determines {t C C' : ℕ}
    (hw : ∀ j < t, shortcutStep^[j] C % 2 = shortcutStep^[j] C' % 2)
    (h1 : shortcutStep^[t] C = 1) (h2 : shortcutStep^[t] C' = 1) : C = C' := by
  have hm := GuardedGapChildBounds.parity_congruence t C C' hw
  have key : ∀ {a b : ℕ}, a ≤ b → a ≡ b [MOD 2 ^ t] → shortcutStep^[t] a = 1 →
      shortcutStep^[t] b = 1 → a = b := by
    intro a b hab hm ha hb
    obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hab).mp hm
    rw [show b = a + 2 ^ t * s by omega, shortcutIterate_add_pow, ha] at hb
    have h0 : shortcutSlope t a * s = 0 := by omega
    rcases Nat.mul_eq_zero.mp h0 with h | h
    · rw [ShadowSlopeBridge.slope_eq] at h
      exact absurd h (pow_ne_zero _ (by norm_num))
    · subst h; omega
  rcases le_total C C' with h | h
  · exact key h hm h1 h2
  · exact (key h hm.symm h2 h1).symm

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

theorem halve_odd (k : ℕ) : ∀ y, odd k (2 ^ k * y) = 0 := by
  induction k with
  | zero => intro y; simp [odd]
  | succ k ih =>
    intro y
    have he : Even (2 ^ (k + 1) * y) := ⟨2 ^ k * y, by ring⟩
    have hT : shortcutStep (2 ^ (k + 1) * y) = 2 ^ k * y := by
      unfold shortcutStep
      rw [if_pos he, show 2 ^ (k + 1) * y = 2 * (2 ^ k * y) by ring]
      omega
    rw [odd.eq_2, hT, ih, show 2 ^ (k + 1) * y % 2 = 0 by
      rw [show 2 ^ (k + 1) * y = 2 * (2 ^ k * y) by ring]; omega]

/-- The sharp family `C = (2^(A0+2) − 8)/3` with `A0 = 11 + 18q`. -/
def C (q : ℕ) : ℕ := (2 ^ (13 + 18 * q) - 8) / 3

theorem family_mod (q : ℕ) : C q % 576 = 424 := by
  have h27 : (2 ^ 18) ^ q ≡ 1 [MOD 27] := by
    have : 2 ^ 18 ≡ 1 [MOD 27] := by decide
    simpa using this.pow q
  have hX : 2 ^ (13 + 18 * q) ≡ 2 ^ 13 [MOD 1728] := by
    have := h27.mul_left' (2 ^ 13)
    rw [mul_one, ← pow_mul, ← pow_add] at this
    exact Nat.ModEq.of_dvd (by norm_num) this
  unfold Nat.ModEq at hX
  have hge : 8 ≤ 2 ^ (13 + 18 * q) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ 13 + 18 * q))
  unfold C
  generalize 2 ^ (13 + 18 * q) = X at hX hge
  norm_num at hX
  omega

theorem family_orbit (q : ℕ) :
    shortcutStep^[13 + 18 * q] (C q) = 1 ∧ odd (13 + 18 * q) (C q) = 1 := by
  set X := 2 ^ (10 + 18 * q) with hXdef
  have hX3 : X % 3 = 1 := by
    rw [hXdef, show 10 + 18 * q = 2 * (5 + 9 * q) by ring, pow_mul, Nat.pow_mod]; norm_num
  have hX2 : X = 2 * 2 ^ (9 + 18 * q) := by
    rw [hXdef]; ring
  have hC : C q = 2 ^ 3 * ((X - 1) / 3) := by
    unfold C
    rw [show 13 + 18 * q = 3 + (10 + 18 * q) by ring, pow_add, ← hXdef]
    have : 1 ≤ X := by omega
    rw [show (2 : ℕ) ^ 3 = 8 by norm_num]
    omega
  have hD : (X - 1) / 3 % 2 = 1 := by omega
  have hTD : shortcutStep ((X - 1) / 3) = 2 ^ (9 + 18 * q) * 1 := by
    unfold shortcutStep
    rw [if_neg (Nat.not_even_iff.mpr hD)]
    omega
  constructor
  · rw [show 13 + 18 * q = (9 + 18 * q) + (1 + 3) by ring,
      Function.iterate_add_apply shortcutStep (9 + 18 * q) (1 + 3),
      Function.iterate_add_apply shortcutStep 1 3, hC, halve_iter, Function.iterate_one, hTD,
      halve_iter]
  · rw [show 13 + 18 * q = 3 + (1 + (9 + 18 * q)) by ring,
      ShadowClockFArithmetic.odd_add 3 (1 + (9 + 18 * q)),
      ShadowClockFArithmetic.odd_add 1 (9 + 18 * q), hC, halve_iter, halve_odd,
      Function.iterate_one, hTD, halve_odd]
    simp [odd, hD]

end CollatzConjecture.PhiFactorBounds
