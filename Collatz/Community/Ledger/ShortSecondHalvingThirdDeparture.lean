import Mathlib

/-!
# Short second halving: the arithmetic of the third departure (n-b34d344e48)

Kernel-checked arithmetic core of the note "Prescribed short second halves admit a
third-departure payment" (@JulianJuan, n-b34d344e48), for the (3;0,3) height-four callback.

Valuations are `multiplicity p n : ℕ` (this Mathlib's natural-number `p`-adic valuation;
`padicValNat p n = multiplicity p n` is `Nat.padicValNat_def`).

* `v3_W_succ`: if `2^H W = 3^J t - 1`, `t ≥ 1`, `H ≥ 1` and `J > v₃(2^H - 1)` then
  `v₃(W+1) = v₃(2^H - 1)`.
* `v3_two_pow_sub_one_odd` / `_even`: `v₃(2^H - 1) = 0` for odd `H`, `= 1 + v₃(H)` for even `H ≥ 2`.
* `realize_K`: `3^J t + 2^H - 1 = 2^(H+K) u` gives `W + 1 = 2^K u`; with `u` odd this is an exact
  second halving of length `K` after `W + 1`, and `v₂(3^J t - 1) = H` exactly (`v2_first_exact`).
* `v2_third`: `3^K u ≡ 1 + 2^R (mod 2^(R+1))`, `R ≥ 1` gives `v₂(3^K u - 1) = R` exactly.

Not covered here (needs the original wallet `B`, the 38-price and the departure estimate
n-dc513730d0): the `(2/3)^c` rise bound along `O^k I^i`, the two 38-payments below `B`, and
the replay `e = 352, J = 107, H = 2, K = 41, R = 97`.
-/

namespace ShortSecondHalvingThirdDeparture

/-- If `3^(v₃ b + 1) ∣ a` and `b ≠ 0` then `v₃(a + b) = v₃ b`. -/
theorem v3_add_of_dvd (a b : ℕ) (hb : b ≠ 0) (h : 3 ^ (multiplicity 3 b + 1) ∣ a) :
    multiplicity 3 (a + b) = multiplicity 3 b := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb 3 (by norm_num)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hv : multiplicity 3 (3 ^ e * m) = e := by
    rw [Nat.multiplicity_mul (by positivity) hm0, Nat.multiplicity_prime_pow,
      multiplicity_eq_zero_of_not_dvd hm, add_zero]
  rw [hv] at h ⊢
  obtain ⟨k, hk⟩ := h
  have hsum : a + 3 ^ e * m = 3 ^ e * (m + 3 * k) := by rw [hk]; ring
  have hnd : ¬ 3 ∣ m + 3 * k := fun hd => hm ((Nat.dvd_add_left (dvd_mul_right 3 k)).mp hd)
  have hne : m + 3 * k ≠ 0 := by omega
  rw [hsum, Nat.multiplicity_mul (by positivity) hne, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd hnd, add_zero]

theorem v3_two_pow (H : ℕ) : multiplicity 3 (2 ^ H) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [Nat.multiplicity_pow, multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ (3 : ℕ) ∣ 2),
    mul_zero]

/-- n-b34d344e48: `c = v₃(W+1) = v₃(2^H - 1)` whenever `J > v₃(2^H - 1)`. -/
theorem v3_W_succ (J H t W : ℕ) (hH : 1 ≤ H) (ht : 1 ≤ t)
    (hW : 2 ^ H * W = 3 ^ J * t - 1) (hJ : multiplicity 3 (2 ^ H - 1) < J) :
    multiplicity 3 (W + 1) = multiplicity 3 (2 ^ H - 1) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h2 : 2 ≤ 2 ^ H := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hH
  have h3 : 1 ≤ 3 ^ J * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key : 2 ^ H * (W + 1) = 3 ^ J * t + (2 ^ H - 1) := by
    rw [mul_add, hW]; omega
  have hb : 2 ^ H - 1 ≠ 0 := by omega
  have hdiv : 3 ^ (multiplicity 3 (2 ^ H - 1) + 1) ∣ 3 ^ J * t :=
    Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 (by omega)) t
  have e1 := v3_add_of_dvd _ _ hb hdiv
  rw [← key, Nat.multiplicity_mul (by positivity) (by omega), v3_two_pow, zero_add] at e1
  exact e1

/-- `v₃(2^H - 1) = 0` for odd `H`. -/
theorem v3_two_pow_sub_one_odd (m : ℕ) : multiplicity 3 (2 ^ (2 * m + 1) - 1) = 0 := by
  apply multiplicity_eq_zero_of_not_dvd
  have h4 : 2 ^ (2 * m + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  have h1 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_two_pow
  omega

/-- `v₃(2^H - 1) = 1 + v₃(H)` for even `H = 2m ≥ 2` (lifting the exponent). -/
theorem v3_two_pow_sub_one_even (m : ℕ) (hm : m ≠ 0) :
    multiplicity 3 (2 ^ (2 * m) - 1) = 1 + multiplicity 3 (2 * m) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have e : 2 ^ (2 * m) - 1 = 4 ^ m - 1 ^ m := by rw [pow_mul, one_pow]; norm_num
  rw [e, Nat.multiplicity_pow_sub_pow (by decide) (by norm_num) (by norm_num) (by norm_num) hm,
    Nat.multiplicity_mul (by norm_num) hm,
    multiplicity_eq_zero_of_not_dvd (show ¬ (3 : ℕ) ∣ 2 by norm_num)]
  norm_num [Nat.Prime.multiplicity_self]

/-- Exact realization of the second halving: `3^J t + 2^H - 1 = 2^(H+K) u` gives
`W + 1 = 2^K u`. -/
theorem realize_K (J H K t W u : ℕ) (ht : 1 ≤ t)
    (hW : 2 ^ H * W = 3 ^ J * t - 1)
    (hu : 3 ^ J * t + (2 ^ H - 1) = 2 ^ (H + K) * u) :
    W + 1 = 2 ^ K * u := by
  have h2 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  have h3 : 1 ≤ 3 ^ J * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key : 2 ^ H * (W + 1) = 2 ^ H * (2 ^ K * u) := by
    rw [mul_add, hW, ← mul_assoc, ← pow_add, ← hu]; omega
  exact Nat.eq_of_mul_eq_mul_left (by positivity) key

/-- Under the realization equation with `K ≥ 1`, the first halving is exactly `H`:
`v₂(3^J t - 1) = H` (`W` is odd). -/
theorem v2_first_exact (J H K t W u : ℕ) (hK : 1 ≤ K) (ht : 1 ≤ t)
    (hW : 2 ^ H * W = 3 ^ J * t - 1)
    (hu : 3 ^ J * t + (2 ^ H - 1) = 2 ^ (H + K) * u) :
    multiplicity 2 (3 ^ J * t - 1) = H ∧ W % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hr := realize_K J H K t W u ht hW hu
  have hWodd : W % 2 = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have : W + 1 = 2 * (2 ^ k * u) := by rw [hr, pow_succ]; ring
    omega
  have hW0 : W ≠ 0 := by omega
  refine ⟨?_, hWodd⟩
  rw [← hW, Nat.multiplicity_mul (by positivity) hW0, Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd (by omega), add_zero]

/-- Exact third halving: `3^K u ≡ 1 + 2^R (mod 2^(R+1))`, `R ≥ 1` gives `v₂(3^K u - 1) = R`. -/
theorem v2_third (K R u : ℕ) (hR : 1 ≤ R)
    (h : 3 ^ K * u ≡ 1 + 2 ^ R [MOD 2 ^ (R + 1)]) :
    multiplicity 2 (3 ^ K * u - 1) = R := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2R : 2 ≤ 2 ^ R := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hlt : 1 + 2 ^ R < 2 ^ (R + 1) := by rw [pow_succ]; omega
  have hmod : 3 ^ K * u % 2 ^ (R + 1) = 1 + 2 ^ R := by
    rw [h, Nat.mod_eq_of_lt hlt]
  have hdecomp := Nat.div_add_mod (3 ^ K * u) (2 ^ (R + 1))
  rw [hmod] at hdecomp
  set q := 3 ^ K * u / 2 ^ (R + 1)
  have hx : 3 ^ K * u - 1 = 2 ^ R * (2 * q + 1) := by
    rw [← hdecomp, pow_succ]; ring_nf; omega
  rw [hx, Nat.multiplicity_mul (by positivity) (by omega), Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd (by omega), add_zero]

end ShortSecondHalvingThirdDeparture

#print axioms ShortSecondHalvingThirdDeparture.v3_W_succ
#print axioms ShortSecondHalvingThirdDeparture.v3_two_pow_sub_one_odd
#print axioms ShortSecondHalvingThirdDeparture.v3_two_pow_sub_one_even
#print axioms ShortSecondHalvingThirdDeparture.realize_K
#print axioms ShortSecondHalvingThirdDeparture.v2_first_exact
#print axioms ShortSecondHalvingThirdDeparture.v2_third
