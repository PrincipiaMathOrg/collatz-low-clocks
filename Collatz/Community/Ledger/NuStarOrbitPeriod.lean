import Collatz.Community.Ledger.LiftOrbitTstarCoset

/-!
# Exact period of the `ν*` lift orbit (all `j`)

Part lean-30482650a8b3 (mechanism by @tcejvan19, n-afac4e3a0a / n-5c31ee5686; abstract model
and Python replay by @ryansandford, n-48e4470f99). Companion to `LiftOrbitTstarCoset`.

For `k ≥ 2`, `c` odd and `A = 1 + 2^k c`:

* `pow_two_pow_mul_odd` : `A^(2^v w) = 1 + 2^(k+v) d` with `d` odd, for every odd `w`
  (elementary: first-order binomial form, then squaring; no LTE library);
* `dvd_pow_sub_one_iff` : `2^(k+n) ∣ A^P - 1 ↔ 2^n ∣ P` for every `P` and `n`
  (exact 2-adic valuation `v₂(A^P - 1) = k + v₂ P`);
* `orderOf_eq` : `A` has multiplicative order exactly `2^n` in `ZMod (2^(k+n))`;
* `nu_period_zmod` : for `u` odd and `A·y = 1` in `ZMod (2^(k+n+s))`, the orbit
  `ν_m = 2^s u · y^m` satisfies `ν_(m+P) = ν_m ↔ 2^n ∣ P`; so its exact minimal period
  is `2^n`. With `k = 15`, `n = j - s` this is the period `2^(j-s)` of `ν*_m` mod `2^(j+15)`.
* `three_pow_8192_eq`, `orderOf_three_pow_8192` : `3^8192 = 1 + 2^15 · liftC`, so
  `3^8192` has order exactly `2^n` mod `2^(15+n)`.

Not covered here: the coset/equal-frequency statement for `t*_m` beyond `j ≤ 15`, the step
constancy criterion `j ≤ s + 15`, and the identification with the project's `t*` definition.
-/

namespace CollatzConjecture.NuStarOrbitPeriod

/-- First-order binomial form of `(1 + 2^k c)^n`. -/
theorem pow_first_order (k c n : ℕ) :
    ∃ r, (1 + 2 ^ k * c) ^ n = 1 + 2 ^ k * (n * c + 2 ^ k * r) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + c * (n * c + 2 ^ k * r), ?_⟩
    rw [pow_succ, hr]
    ring

theorem odd_pow_form {k c w : ℕ} (hk : 1 ≤ k) (hc : Odd c) (hw : Odd w) :
    ∃ d, Odd d ∧ (1 + 2 ^ k * c) ^ w = 1 + 2 ^ k * d := by
  obtain ⟨r, hr⟩ := pow_first_order k c w
  refine ⟨w * c + 2 ^ k * r, ?_, hr⟩
  have h2 : Even (2 ^ k * r) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ⟨2 ^ k' * r, by ring⟩
  exact (hw.mul hc).add_even h2

theorem sq_form {m d : ℕ} (hm : 2 ≤ m) (hd : Odd d) :
    ∃ d', Odd d' ∧ (1 + 2 ^ m * d) ^ 2 = 1 + 2 ^ (m + 1) * d' := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  refine ⟨d + 2 ^ (m' + 1) * d ^ 2, ?_, by ring⟩
  have h2 : Even (2 ^ (m' + 1) * d ^ 2) := ⟨2 ^ m' * d ^ 2, by ring⟩
  exact hd.add_even h2

/-- `A^(2^v w) = 1 + 2^(k+v) d` with `d` odd. -/
theorem pow_two_pow_mul_odd {k c : ℕ} (hk : 2 ≤ k) (hc : Odd c) (w : ℕ) (hw : Odd w)
    (v : ℕ) : ∃ d, Odd d ∧ (1 + 2 ^ k * c) ^ (2 ^ v * w) = 1 + 2 ^ (k + v) * d := by
  induction v with
  | zero =>
    obtain ⟨d, hd, h⟩ := odd_pow_form (k := k) (by omega) hc hw
    refine ⟨d, hd, ?_⟩
    rw [pow_zero, one_mul, add_zero]
    exact h
  | succ v ih =>
    obtain ⟨d, hd, h⟩ := ih
    obtain ⟨d', hd', h'⟩ := sq_form (m := k + v) (by omega) hd
    refine ⟨d', hd', ?_⟩
    rw [show 2 ^ (v + 1) * w = (2 ^ v * w) * 2 by ring, pow_mul, h, h',
      show k + v + 1 = k + (v + 1) by omega]

theorem exists_two_pow_mul_odd (P : ℕ) : P ≠ 0 → ∃ v w, Odd w ∧ P = 2 ^ v * w := by
  refine Nat.strong_induction_on P (fun P ih => ?_)
  intro hP
  rcases Nat.even_or_odd P with ⟨q, hq⟩ | hodd
  · have hq0 : q ≠ 0 := by omega
    obtain ⟨v, w, hw, hqw⟩ := ih q (by omega) hq0
    exact ⟨v + 1, w, hw, by rw [hq, hqw]; ring⟩
  · exact ⟨0, P, hodd, by simp⟩

theorem two_pow_dvd_two_pow_mul_odd_iff {a b d : ℕ} (hd : Odd d) :
    2 ^ a ∣ 2 ^ b * d ↔ a ≤ b := by
  constructor
  · intro h
    have hcop : Nat.Coprime (2 ^ a) d := ((Nat.coprime_two_right.mpr hd).pow_right a).symm
    have h' : 2 ^ a ∣ 2 ^ b := hcop.dvd_of_dvd_mul_right h
    by_contra hlt
    push_neg at hlt
    have h1 : 2 ^ (b + 1) ∣ 2 ^ b := (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hlt)).trans h'
    have h2 := Nat.le_of_dvd (Nat.two_pow_pos b) h1
    rw [pow_succ] at h2
    have := Nat.two_pow_pos b
    omega
  · intro h
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 h) d

/-- Exact 2-adic valuation: `2^(k+n) ∣ A^P - 1 ↔ 2^n ∣ P` for every `P`. -/
theorem dvd_pow_sub_one_iff {k c : ℕ} (hk : 2 ≤ k) (hc : Odd c) (P n : ℕ) :
    2 ^ (k + n) ∣ (1 + 2 ^ k * c) ^ P - 1 ↔ 2 ^ n ∣ P := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  obtain ⟨v, w, hw, rfl⟩ := exists_two_pow_mul_odd P (by omega)
  obtain ⟨d, hd, h⟩ := pow_two_pow_mul_odd hk hc w hw v
  rw [h, Nat.add_sub_cancel_left, two_pow_dvd_two_pow_mul_odd_iff hd,
    two_pow_dvd_two_pow_mul_odd_iff hw]
  omega

/-- `A^P = 1` in `ZMod (2^(k+n))` iff `2^n ∣ P`. -/
theorem pow_eq_one_iff {k c : ℕ} (hk : 2 ≤ k) (hc : Odd c) (n P : ℕ) :
    ((1 + 2 ^ k * c : ℕ) : ZMod (2 ^ (k + n))) ^ P = 1 ↔ 2 ^ n ∣ P := by
  have h1 : 1 ≤ (1 + 2 ^ k * c) ^ P := Nat.one_le_pow _ _ (by omega)
  rw [← Nat.cast_pow, ← sub_eq_zero, ← Nat.cast_one (R := ZMod (2 ^ (k + n))),
    ← Nat.cast_sub h1, CharP.cast_eq_zero_iff (ZMod (2 ^ (k + n))) (2 ^ (k + n))]
  exact dvd_pow_sub_one_iff hk hc P n

/-- `A = 1 + 2^k c` has order exactly `2^n` modulo `2^(k+n)`. -/
theorem orderOf_eq {k c : ℕ} (hk : 2 ≤ k) (hc : Odd c) (n : ℕ) :
    orderOf ((1 + 2 ^ k * c : ℕ) : ZMod (2 ^ (k + n))) = 2 ^ n := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((pow_eq_one_iff hk hc n _).2 dvd_rfl)
  · exact (pow_eq_one_iff hk hc n _).1 (pow_orderOf_eq_one _)

/-- `A` is invertible modulo every power of two. -/
theorem exists_inv {k c : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    ∃ y : ZMod (2 ^ M), ((1 + 2 ^ k * c : ℕ) : ZMod (2 ^ M)) * y = 1 := by
  have hodd : Odd (1 + 2 ^ k * c) := by
    have : Even (2 ^ k * c) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right c
    exact this.one_add
  have hcop : Nat.Coprime (1 + 2 ^ k * c) (2 ^ M) :=
    (Nat.coprime_two_right.mpr hodd).pow_right M
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (2 ^ M))ˣ), ?_⟩
  rw [← ZMod.coe_unitOfCoprime _ hcop, Units.mul_inv]

/-- In any commutative ring, the orbit `a · y^m` with `A · y = 1` returns after `P` steps
iff `a · A^P = a`. -/
theorem nu_period_iff {R : Type*} [CommRing R] (A y a : R) (hy : A * y = 1) (m P : ℕ) :
    a * y ^ (m + P) = a * y ^ m ↔ a * A ^ P = a := by
  have hAy : ∀ t : ℕ, A ^ t * y ^ t = 1 := fun t => by rw [← mul_pow, hy, one_pow]
  constructor
  · intro h
    have e1 : a * y ^ (m + P) * A ^ (m + P) = a := by
      rw [show a * y ^ (m + P) * A ^ (m + P) = a * (A ^ (m + P) * y ^ (m + P)) by ring,
        hAy, mul_one]
    have e2 : a * y ^ m * A ^ (m + P) = a * A ^ P := by
      rw [show a * y ^ m * A ^ (m + P) = a * A ^ P * (A ^ m * y ^ m) by ring, hAy, mul_one]
    rw [← e2, ← h, e1]
  · intro h
    calc a * y ^ (m + P) = (a * A ^ P) * y ^ (m + P) := by rw [h]
      _ = a * y ^ m * (A ^ P * y ^ P) := by ring
      _ = a * y ^ m := by rw [hAy, mul_one]

/-- **Exact period of the `ν*` orbit.** Modulo `2^(k+n+s)`, with `ν_m = 2^s u · y^m`,
`u` odd and `y = A⁻¹`, `ν_(m+P) = ν_m` iff `2^n ∣ P`. -/
theorem nu_period_zmod {k c s u : ℕ} (hk : 2 ≤ k) (hc : Odd c) (hu : Odd u) (n : ℕ)
    (y : ZMod (2 ^ (k + n + s))) (hy : ((1 + 2 ^ k * c : ℕ) : ZMod (2 ^ (k + n + s))) * y = 1)
    (m P : ℕ) :
    ((2 ^ s * u : ℕ) : ZMod (2 ^ (k + n + s))) * y ^ (m + P)
        = ((2 ^ s * u : ℕ) : ZMod (2 ^ (k + n + s))) * y ^ m ↔ 2 ^ n ∣ P := by
  rw [nu_period_iff _ y _ hy]
  set A := 1 + 2 ^ k * c with hA
  have h1 : 1 ≤ A ^ P := Nat.one_le_pow _ _ (by omega)
  have hle : 2 ^ s * u ≤ 2 ^ s * u * A ^ P := by
    calc 2 ^ s * u = 2 ^ s * u * 1 := (mul_one _).symm
      _ ≤ 2 ^ s * u * A ^ P := Nat.mul_le_mul (le_refl _) h1
  rw [← Nat.cast_pow, ← Nat.cast_mul, ← sub_eq_zero, ← Nat.cast_sub hle,
    CharP.cast_eq_zero_iff (ZMod (2 ^ (k + n + s))) (2 ^ (k + n + s))]
  have e : 2 ^ s * u * A ^ P - 2 ^ s * u = 2 ^ s * (u * (A ^ P - 1)) := by
    obtain ⟨D, hD⟩ : ∃ D, A ^ P = 1 + D := ⟨A ^ P - 1, by omega⟩
    rw [hD, Nat.add_sub_cancel_left, mul_add, mul_one, Nat.add_sub_cancel_left]
    ring
  rw [e, show 2 ^ (k + n + s) = 2 ^ s * 2 ^ (k + n) by ring,
    Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos s),
    Nat.Coprime.dvd_mul_left (((Nat.coprime_two_right.mpr hu).pow_right _).symm)]
  exact dvd_pow_sub_one_iff hk hc P n

/-! ## The concrete lift step `3^8192 = 1 + 2^15 · liftC` -/

theorem three_pow_8192_eq : 3 ^ 8192 = 1 + 2 ^ 15 * LiftOrbitTstarCoset.liftC := by
  have h := LiftOrbitTstarCoset.three_pow_8192_mod_two_pow_sixteen
  have hdiv : 3 ^ 8192 = 2 ^ 16 * (3 ^ 8192 / 2 ^ 16) + (2 ^ 15 + 1) := by
    rw [← h]
    exact (Nat.div_add_mod _ _).symm
  unfold LiftOrbitTstarCoset.liftC
  generalize 3 ^ 8192 = X at h hdiv ⊢
  omega

/-- `3^8192` has order exactly `2^n` modulo `2^(15+n)`. -/
theorem orderOf_three_pow_8192 (n : ℕ) :
    orderOf ((3 ^ 8192 : ℕ) : ZMod (2 ^ (15 + n))) = 2 ^ n := by
  rw [three_pow_8192_eq]
  exact orderOf_eq (by norm_num) LiftOrbitTstarCoset.liftC_odd n

/-- The lift-orbit `ν*` with `c = liftC`: exact period `2^(j-s)` modulo `2^(j+15)`,
written with `j = n + s`. -/
theorem nu_star_period (s u : ℕ) (hu : Odd u) (n : ℕ) (y : ZMod (2 ^ (15 + n + s)))
    (hy : ((1 + 2 ^ 15 * LiftOrbitTstarCoset.liftC : ℕ) : ZMod (2 ^ (15 + n + s))) * y = 1)
    (m P : ℕ) :
    ((2 ^ s * u : ℕ) : ZMod (2 ^ (15 + n + s))) * y ^ (m + P)
        = ((2 ^ s * u : ℕ) : ZMod (2 ^ (15 + n + s))) * y ^ m ↔ 2 ^ n ∣ P :=
  nu_period_zmod (by norm_num) LiftOrbitTstarCoset.liftC_odd hu n y hy m P

end CollatzConjecture.NuStarOrbitPeriod
