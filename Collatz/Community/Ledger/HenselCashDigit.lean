import Mathlib

/-!
# Hensel digit obstruction for the cash congruence (`τ ≡ 4 mod 6`)

Part lean-80df1d7e43c9 (statement by @tcejvan19). In the cash congruence the 3-adic digits
`δ_q` obey `δ_(q+1) = (2^(a_q) (2 δ_q - 1) + 1)/3`, starting from `δ₁ = (1 - 2^(-τ))/3`.
Elements of `ℤ₃` are represented by integers modulo powers of `3`; `x` stands for any
representative of `2^(-τ)` (`2^τ x ≡ 1`).

* `parity_forcing` : `3 ∣ 2^a (2δ - 1) + 1` (the next digit is `3`-integral) iff
  `a` even and `δ ≡ 0`, or `a` odd and `δ ≡ 1 (mod 3)`;
* `hensel_obstruction` : if `δ ≡ 2 (mod 3)`, no `a` makes the next digit integral;
* `delta_one_integral_iff` : `δ₁` is `3`-integral iff `τ` is even;
* `inverse_mod_nine`, `delta_one_mod_three` : for every `τ ≡ 4 (mod 6)`, `1 - x ≡ 6 (mod 9)`,
  so `δ₁ ≡ 2 (mod 3)`;
* `no_paying_word` : for every `τ ≡ 4 (mod 6)` and every `a₁`, `δ₂` is not `3`-integral; so no
  paying word with `j ≥ 2` exists in that class.
-/

namespace CollatzConjecture.HenselCashDigit

theorem two_pow_even_mod (q : ℕ) : ∃ k : ℤ, (2 : ℤ) ^ (q + q) = 3 * k + 1 := by
  obtain ⟨k, hk⟩ := sub_dvd_pow_sub_pow (4 : ℤ) 1 q
  refine ⟨k, ?_⟩
  rw [← two_mul, pow_mul]
  norm_num at hk ⊢
  linarith

theorem two_pow_odd_mod (q : ℕ) : ∃ k : ℤ, (2 : ℤ) ^ (2 * q + 1) = 3 * k + 2 := by
  obtain ⟨k, hk⟩ := sub_dvd_pow_sub_pow (4 : ℤ) 1 q
  refine ⟨2 * k, ?_⟩
  rw [pow_succ, pow_mul]
  norm_num at hk ⊢
  linarith

/-- **Parity forcing.** The next digit is integral iff (`a` even, `δ ≡ 0`) or
(`a` odd, `δ ≡ 1`) modulo `3`. -/
theorem parity_forcing (δ : ℤ) (a : ℕ) :
    (3 : ℤ) ∣ 2 ^ a * (2 * δ - 1) + 1 ↔ (Even a ∧ δ % 3 = 0) ∨ (Odd a ∧ δ % 3 = 1) := by
  rcases Nat.even_or_odd a with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨k, hk⟩ := two_pow_even_mod q
    have e : (2 : ℤ) ^ (q + q) * (2 * δ - 1) + 1 = 3 * (k * (2 * δ - 1)) + 2 * δ := by
      rw [hk]; ring
    rw [e]
    generalize k * (2 * δ - 1) = Y
    have hev : Even (q + q) := ⟨q, rfl⟩
    have hnodd : ¬ Odd (q + q) := Nat.not_odd_iff_even.mpr hev
    constructor
    · intro h
      exact Or.inl ⟨hev, by omega⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · omega
      · exact absurd h hnodd
  · obtain ⟨k, hk⟩ := two_pow_odd_mod q
    have e : (2 : ℤ) ^ (2 * q + 1) * (2 * δ - 1) + 1 = 3 * (k * (2 * δ - 1)) + (4 * δ - 1) := by
      rw [hk]; ring
    rw [e]
    generalize k * (2 * δ - 1) = Y
    have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
    have hnev : ¬ Even (2 * q + 1) := Nat.not_even_iff_odd.mpr hodd
    constructor
    · intro h
      exact Or.inr ⟨hodd, by omega⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h hnev
      · omega

/-- **Hensel obstruction.** A digit `δ ≡ 2 (mod 3)` has no integral successor. -/
theorem hensel_obstruction (δ : ℤ) (hδ : δ % 3 = 2) (a : ℕ) :
    ¬ (3 : ℤ) ∣ 2 ^ a * (2 * δ - 1) + 1 := by
  intro h
  rcases (parity_forcing δ a).1 h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> omega

/-- `δ₁ = (1 - 2^(-τ))/3` is `3`-integral iff `τ` is even. -/
theorem delta_one_integral_iff (τ : ℕ) (x : ℤ) (hx : (2 : ℤ) ^ τ * x ≡ 1 [ZMOD 3]) :
    (3 : ℤ) ∣ 1 - x ↔ Even τ := by
  rcases Nat.even_or_odd τ with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨k, hk⟩ := two_pow_even_mod q
    rw [hk] at hx
    unfold Int.ModEq at hx
    have e : (3 * k + 1) * x = 3 * (k * x) + x := by ring
    rw [e] at hx
    generalize k * x = Z at hx
    exact ⟨fun _ => ⟨q, rfl⟩, fun _ => by omega⟩
  · obtain ⟨k, hk⟩ := two_pow_odd_mod q
    rw [hk] at hx
    unfold Int.ModEq at hx
    have e : (3 * k + 2) * x = 3 * (k * x) + 2 * x := by ring
    rw [e] at hx
    generalize k * x = Z at hx
    refine ⟨fun h => ?_, fun h => absurd h (Nat.not_even_iff_odd.mpr ⟨q, rfl⟩)⟩
    exfalso
    omega

theorem two_pow_tau_mod_nine (t : ℕ) : ∃ k : ℤ, (2 : ℤ) ^ (6 * t + 4) = 9 * k + 7 := by
  obtain ⟨j, hj⟩ := sub_dvd_pow_sub_pow (64 : ℤ) 1 t
  refine ⟨112 * j + 1, ?_⟩
  rw [pow_add, pow_mul]
  norm_num at hj ⊢
  linarith

/-- For `τ ≡ 4 (mod 6)`, every representative `x` of `2^(-τ)` has `1 - x ≡ 6 (mod 9)`. -/
theorem inverse_mod_nine (τ : ℕ) (hτ : τ % 6 = 4) (x : ℤ)
    (hx : (2 : ℤ) ^ τ * x ≡ 1 [ZMOD 9]) : (1 - x) % 9 = 6 := by
  obtain ⟨t, rfl⟩ : ∃ t, τ = 6 * t + 4 := ⟨τ / 6, by omega⟩
  obtain ⟨k, hk⟩ := two_pow_tau_mod_nine t
  rw [hk] at hx
  unfold Int.ModEq at hx
  have e : (9 * k + 7) * x = 9 * (k * x) + 7 * x := by ring
  rw [e] at hx
  generalize k * x = Z at hx
  omega

/-- For `τ ≡ 4 (mod 6)`, `δ₁ = (1 - x)/3` is an integer with `δ₁ ≡ 2 (mod 3)`. -/
theorem delta_one_mod_three (τ : ℕ) (hτ : τ % 6 = 4) (x : ℤ)
    (hx : (2 : ℤ) ^ τ * x ≡ 1 [ZMOD 9]) : 3 * ((1 - x) / 3) = 1 - x ∧ ((1 - x) / 3) % 3 = 2 := by
  have h := inverse_mod_nine τ hτ x hx
  omega

/-- **No paying word with `j ≥ 2` when `τ ≡ 4 (mod 6)`**: whatever `a₁`, the digit
`δ₂ = (2^(a₁) (2 δ₁ - 1) + 1)/3` is not `3`-integral. -/
theorem no_paying_word (τ : ℕ) (hτ : τ % 6 = 4) (x : ℤ)
    (hx : (2 : ℤ) ^ τ * x ≡ 1 [ZMOD 9]) (a : ℕ) :
    ¬ (3 : ℤ) ∣ 2 ^ a * (2 * ((1 - x) / 3) - 1) + 1 :=
  hensel_obstruction _ (delta_one_mod_three τ hτ x hx).2 a

end CollatzConjecture.HenselCashDigit
