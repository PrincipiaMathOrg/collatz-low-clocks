import Mathlib
import Collatz.Community.Ledger.AffineSyncSlope
import Collatz.Community.Ledger.DyadicPowerLift
import Collatz.Community.Ledger.OddRunValuation
import Collatz.Community.Ledger.TriplingMersenneClockCore

/-! # Ordinary synchronization lifted through the pure Mersenne exponent classes

Part lean-166e4929a3f1, n-42ab4a268e §1.  For `B j = 10 + 144 · parentIndex j` and
`J = exponent j = 253 + 4374 j`, the two ordinary arms are `3^J - 1` and `3^(J-3) - 1` at clock
`J + 5` (`arms`), i.e. `27 Y - 1` and `Y - 1` with `Y = 9^(125+2187 j) = 1 + 8 q`; three more
steps give `10 + 81 q` and `q` (`tail_left`, `tail_right`).  `good_in_class` is the synchronizing
lemma `AffineSync.sync` inside a prescribed dyadic class, and `DyadicPowerLift.pure_lift` moves
the required class of `q` back to a sub-progression of indices.  Result (`main`): for every
`j₀` and `d > 0` there are `k`, `r < 2^k`, `L` with
`T^(J+5+L) (B j) = T^(J+5+L) (9 B j - 1)` for all `j = j₀ + d (r + 2^k z)`. -/

namespace CollatzConjecture.MersenneSyncLift


open CollatzConjecture AffineSync AffineSyncSlope DyadicPowerLift TriplingMersenneArithmetic

/-- `AffineSync.sync` inside the dyadic class `q₀ + 2^e (·)`. -/
theorem good_in_class (x y G a b q0 e : ℕ) (hG : G % 2 = 1) :
    ∃ R k, R < 2 ^ k ∧ ∀ w,
      shortcutStep^[k + e] (x + G * 3 ^ a * (q0 + 2 ^ e * (R + 2 ^ k * w))) =
      shortcutStep^[k + e] (y + G * 3 ^ b * (q0 + 2 ^ e * (R + 2 ^ k * w))) := by
  obtain ⟨p, hp⟩ := slope_eq_three_pow e (x + G * 3 ^ a * q0)
  obtain ⟨p', hp'⟩ := slope_eq_three_pow e (y + G * 3 ^ b * q0)
  obtain ⟨R, k, hR, h⟩ := sync G (a + p) (b + p') (shortcutStep^[e] (x + G * 3 ^ a * q0))
    (shortcutStep^[e] (y + G * 3 ^ b * q0)) hG
  refine ⟨R, k, hR, fun w => ?_⟩
  have ex : ∀ (x A : ℕ), x + A * (q0 + 2 ^ e * (R + 2 ^ k * w)) =
      (x + A * q0) + 2 ^ e * (A * (R + 2 ^ k * w)) := fun x A => by ring
  rw [Function.iterate_add_apply, Function.iterate_add_apply, ex, ex,
    shortcutIterate_add_pow, shortcutIterate_add_pow, hp, hp']
  have e1 : 3 ^ p * (G * 3 ^ a * (R + 2 ^ k * w)) = G * 3 ^ (a + p) * (R + 2 ^ k * w) := by ring
  have e2 : 3 ^ p' * (G * 3 ^ b * (R + 2 ^ k * w)) = G * 3 ^ (b + p') * (R + 2 ^ k * w) := by
    ring
  rw [e1, e2]
  exact h w

theorem two_pow_exponent (j : ℕ) :
    ∃ z', 2 ^ exponent j = 8192 + 24576 * z' ∧ 2 ^ (exponent j - 8) = 32 + 96 * z' := by
  have hJ : exponent j = 13 + 2 * (120 + 2187 * j) := by unfold exponent; ring
  generalize hn : 120 + 2187 * j = n at hJ
  have hz' : 4 ^ n % 3 = 1 := by
    simpa [Nat.ModEq] using (show 4 ≡ 1 [MOD 3] by decide).pow n
  have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨(4 ^ n - 1) / 3, ?_, ?_⟩
  · rw [hJ, pow_add, pow_mul, show (2 : ℕ) ^ 13 = 8192 by norm_num, show (2 : ℕ) ^ 2 = 4 by norm_num]
    generalize 4 ^ n = P at h1 hz' ⊢
    omega
  · rw [show exponent j - 8 = 5 + 2 * n by omega, pow_add, pow_mul,
      show (2 : ℕ) ^ 5 = 32 by norm_num, show (2 : ℕ) ^ 2 = 4 by norm_num]
    generalize 4 ^ n = P at h1 hz' ⊢
    omega

theorem tower (m u : ℕ) (hu : Odd u) : shortcutStep^[m] (2 ^ m * u - 1) = 3 ^ m * u - 1 := by
  have h := OddRunValuation.iterate_add_one m u hu m le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at h
  generalize 3 ^ m * u = A at h ⊢
  omega

/-- The two ordinary arms at clock `J + 5` (n-42ab4a268e, exact exit from the odd prefixes). -/
theorem arms (j : ℕ) :
    shortcutStep^[exponent j + 5] (10 + 144 * parentIndex j) = 3 ^ exponent j - 1 ∧
    shortcutStep^[exponent j + 5] (9 * (10 + 144 * parentIndex j) - 1) =
      3 ^ (exponent j - 3) - 1 := by
  obtain ⟨z', h2J, h2J8⟩ := two_pow_exponent j
  have hp := power_eq j
  rw [pow_succ, h2J] at hp
  have hJ13 : 13 ≤ exponent j := by unfold exponent; omega
  have hB : 10 + 144 * parentIndex j = 87370 + 2 ^ 5 * (8192 * z') := by
    rw [show (2 : ℕ) ^ 5 = 32 by norm_num]; omega
  have hB9 : 9 * (10 + 144 * parentIndex j) - 1 = 786329 + 2 ^ 13 * (288 * z') := by
    rw [show (2 : ℕ) ^ 13 = 8192 by norm_num]; omega
  have t5 : shortcutStep^[5] 87370 = 8191 := by decide
  have s5 : shortcutSlope 5 87370 = 3 := by decide
  have t13 : shortcutStep^[13] 786329 = 7775 := by decide
  have s13 : shortcutSlope 13 786329 = 81 := by decide
  constructor
  · rw [Function.iterate_add_apply, hB, shortcutIterate_add_pow, t5, s5]
    have : 8191 + 3 * (8192 * z') = 2 ^ exponent j * 1 - 1 := by rw [h2J]; omega
    rw [this, tower _ 1 odd_one, mul_one]
  · rw [show exponent j + 5 = (exponent j - 8) + 13 by omega, Function.iterate_add_apply, hB9,
      shortcutIterate_add_pow, t13, s13]
    have : 7775 + 81 * (288 * z') = 2 ^ (exponent j - 8) * 243 - 1 := by rw [h2J8]; omega
    rw [this, tower _ 243 (by decide), show (243 : ℕ) = 3 ^ 5 by norm_num, ← pow_add,
      show exponent j - 8 + 5 = exponent j - 3 by omega]

theorem tail_left (q : ℕ) : shortcutStep^[3] (27 * (1 + 8 * q) - 1) = 10 + 81 * q := by
  rw [show 27 * (1 + 8 * q) - 1 = 26 + 2 ^ 3 * (27 * q) by
    rw [show (2 : ℕ) ^ 3 = 8 by norm_num]; omega]
  rw [shortcutIterate_add_pow, show shortcutStep^[3] 26 = 10 by decide,
    show shortcutSlope 3 26 = 3 by decide]
  ring

theorem tail_right (q : ℕ) : shortcutStep^[3] (8 * q) = q := by
  have h := shortcutIterate_add_pow 3 0 q
  rw [show shortcutStep^[3] 0 = 0 by decide, show shortcutSlope 3 0 = 1 by decide] at h
  simpa using h

/-- `q j = (9^(125+2187 j) - 1)/8`. -/
def q (j : ℕ) : ℕ := (9 ^ (125 + 2187 * j) - 1) / 8

theorem Y_eq (j : ℕ) : 9 ^ (125 + 2187 * j) = 1 + 8 * q j := by
  have h : 9 ^ (125 + 2187 * j) % 8 = 1 := by
    have := (show 9 ≡ 1 [MOD 8] by decide).pow (125 + 2187 * j)
    simpa [Nat.ModEq] using this
  unfold q
  generalize 9 ^ (125 + 2187 * j) = Y at h ⊢
  omega

theorem three_pow_exponent (j : ℕ) :
    3 ^ exponent j = 27 * (1 + 8 * q j) ∧ 3 ^ (exponent j - 3) = 1 + 8 * q j := by
  rw [← Y_eq]
  constructor
  · rw [show exponent j = 3 + 2 * (125 + 2187 * j) by unfold exponent; ring, pow_add, pow_mul]
    norm_num
  · rw [show exponent j - 3 = 2 * (125 + 2187 * j) by unfold exponent; omega, pow_mul]
    norm_num

/-- **Lifted ordinary synchronization** on the pure Mersenne progression. -/
theorem main (j₀ d : ℕ) (hd : 0 < d) :
    ∃ k r L, r < 2 ^ k ∧ ∀ z : ℕ,
      shortcutStep^[exponent (j₀ + d * (r + 2 ^ k * z)) + 5 + L]
          (10 + 144 * parentIndex (j₀ + d * (r + 2 ^ k * z))) =
      shortcutStep^[exponent (j₀ + d * (r + 2 ^ k * z)) + 5 + L]
          (9 * (10 + 144 * parentIndex (j₀ + d * (r + 2 ^ k * z))) - 1) := by
  obtain ⟨e, d', hd', rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := d) (by omega)
  obtain ⟨R, k, hR, hsync⟩ := good_in_class 10 0 1 4 0 (q j₀ % 2 ^ e) e (by norm_num)
  have hQ : (2 : ℤ) ^ (3 + e) ∣
      (9 : ℤ) ^ (125 + 2187 * j₀) - ((1 + 8 * (q j₀ % 2 ^ e + 2 ^ e * R) : ℕ) : ℤ) := by
    refine ⟨((q j₀ / 2 ^ e : ℕ) : ℤ) - (R : ℤ), ?_⟩
    have h1 : ((9 ^ (125 + 2187 * j₀) : ℕ) : ℤ) = 1 + 8 * (q j₀ : ℤ) := by
      exact_mod_cast Y_eq j₀
    have h2 : (q j₀ : ℤ) = ((q j₀ % 2 ^ e : ℕ) : ℤ) + 2 ^ e * ((q j₀ / 2 ^ e : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div (q j₀) (2 ^ e)).symm
    push_cast at h1 h2 ⊢
    generalize (9 : ℤ) ^ (125 + 2187 * j₀) = Y at h1 ⊢
    rw [pow_add]
    linear_combination h1 + 8 * h2
  obtain ⟨r, hr, hlift⟩ := pure_lift j₀ e d' k hd' _ hQ
  refine ⟨k, r, 3 + (k + e), hr, fun z => ?_⟩
  have hl := hlift z
  generalize hj : j₀ + 2 ^ e * d' * (r + 2 ^ k * z) = j at hl ⊢
  have hmod : (1 + 8 * (q j₀ % 2 ^ e + 2 ^ e * R)) ≡ 9 ^ (125 + 2187 * j) [MOD 2 ^ (3 + e + k)] := by
    rw [Nat.modEq_iff_dvd]
    exact_mod_cast hl
  have hlt : 1 + 8 * (q j₀ % 2 ^ e + 2 ^ e * R) < 2 ^ (3 + e + k) := by
    have h1 : q j₀ % 2 ^ e < 2 ^ e := Nat.mod_lt _ (by positivity)
    have h2 : (R + 1) * 2 ^ e ≤ 2 ^ k * 2 ^ e := Nat.mul_le_mul_right _ hR
    rw [pow_add, pow_add]
    generalize q j₀ % 2 ^ e = c at h1 ⊢
    generalize 2 ^ e = A at h1 h2 ⊢
    generalize 2 ^ k = K at h2 ⊢
    nlinarith
  have hq : q j = q j₀ % 2 ^ e + 2 ^ e * (R + 2 ^ k * (9 ^ (125 + 2187 * j) / 2 ^ (3 + e + k))) := by
    have h := Nat.mod_add_div (9 ^ (125 + 2187 * j)) (2 ^ (3 + e + k))
    rw [← hmod, Nat.mod_eq_of_lt hlt] at h
    generalize (9 ^ (125 + 2187 * j) / 2 ^ (3 + e + k)) = w at h ⊢
    rw [Y_eq j] at h
    rw [show (2 : ℕ) ^ (3 + e + k) * w = 8 * (2 ^ e * (2 ^ k * w)) by
      rw [pow_add, pow_add]; ring] at h
    rw [mul_add]
    generalize 2 ^ e * (2 ^ k * w) = V at h ⊢
    generalize 2 ^ e * R = U at h ⊢
    omega
  rw [show exponent j + 5 + (3 + (k + e)) = (k + e) + (3 + (exponent j + 5)) by ring]
  simp only [Function.iterate_add_apply shortcutStep (k + e) (3 + (exponent j + 5)),
    Function.iterate_add_apply shortcutStep 3 (exponent j + 5)]
  rw [(arms j).1, (arms j).2, (three_pow_exponent j).1, (three_pow_exponent j).2,
    show 1 + 8 * q j - 1 = 8 * q j by omega, tail_left, tail_right, hq]
  have h := hsync (9 ^ (125 + 2187 * j) / 2 ^ (3 + e + k))
  norm_num at h
  exact h

end CollatzConjecture.MersenneSyncLift
