import Mathlib

/-! # Every dyadic charge class `2^40 - 2^e` touches only clock two

A parent `2^d u` (`u` odd) with `3^D u = 1 + 2^g v`, `g ≥ 2`, that lies in the residue class
`2^40 - 2^e` modulo `2^40` (`e ≤ 36`) has depth `d = e`, clock `g = 2` and odd `D`.  So a rank
amendment that charges such a class changes the price of no parent of clock three or more.
The case `e = 3` is `TriplingRankDiscount.binary_only_clock`. -/

namespace CollatzConjecture.TriplingDyadicChargeClass

private theorem three_pow_mod (D : ℕ) :
    (D % 2 = 0 → 3^D % 8 = 1) ∧ (D % 2 = 1 → 3^D % 8 = 3) := by
  induction D with
  | zero => exact ⟨fun _ => by norm_num, fun h => by omega⟩
  | succ n ih =>
    have h : 3^(n+1) % 8 = 3^n % 8 * 3 % 8 := by rw [pow_succ]; omega
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · have t := ih.1 e
      exact ⟨fun h2 => by omega, fun _ => by omega⟩
    · have t := ih.2 e
      exact ⟨fun _ => by omega, fun h2 => by omega⟩

/-- `2^40 = 2^a * (2 * 2^j)` for every `a ≤ 36`. -/
private theorem split (a : ℕ) (ha : a ≤ 36) :
    ∃ j, (1099511627776 : ℕ) = 2^a * (2 * 2^j) := by
  refine ⟨39 - a, ?_⟩
  have e : a + (39 - a + 1) = 40 := by omega
  calc (1099511627776 : ℕ) = 2^40 := by norm_num
    _ = 2^(a + (39 - a + 1)) := by rw [e]
    _ = 2^a * (2 * 2^(39 - a)) := by rw [pow_add, pow_succ]; ring

/-- The class `2^40 - 2^e` modulo `2^40` meets only parents of depth `e`, clock two and odd `D`. -/
theorem charge_class_only_clock_two {e d D g u v : ℕ} (he : e ≤ 36) (odd : Odd u) (hg : 2 ≤ g)
    (phase : D = d + 2 ∨ D = d + 3) (shape : 3^D * u = 1 + 2^g * v)
    (mark : (2^d * u) % 1099511627776 = 1099511627776 - 2^e) :
    d = e ∧ g = 2 ∧ ¬ (2 ∣ D) := by
  have hu : u % 2 = 1 := Nat.odd_iff.mp odd
  have small : 2^e ≤ 68719476736 := by
    calc 2^e ≤ 2^36 := Nat.pow_le_pow_right (by norm_num) he
      _ = 68719476736 := by norm_num
  have key : 2^d * u + 2^e = 1099511627776 * (2^d * u / 1099511627776 + 1) := by
    have h := Nat.div_add_mod (2^d * u) 1099511627776
    omega
  generalize 2^d * u / 1099511627776 + 1 = q at key
  have hde : d = e := by
    rcases Nat.lt_trichotomy d e with h | h | h
    · exfalso
      obtain ⟨j, hK⟩ := split d (by omega)
      obtain ⟨k, hk⟩ : ∃ k, e = d + (k + 1) := ⟨e - d - 1, by omega⟩
      have hE : 2^e = 2^d * (2 * 2^k) := by rw [hk, pow_add, pow_succ]; ring
      have eq1 : 2^d * (u + 2 * 2^k) = 2^d * (2 * (2^j * q)) := by
        rw [mul_add, ← hE, key, hK]; ring
      have c := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^d) eq1
      omega
    · exact h
    · exfalso
      obtain ⟨j, hK⟩ := split e he
      obtain ⟨k, hk⟩ : ∃ k, d = e + (k + 1) := ⟨d - e - 1, by omega⟩
      have hD : 2^d = 2^e * (2 * 2^k) := by rw [hk, pow_add, pow_succ]; ring
      have eq1 : 2^e * (2 * (2^k * u) + 1) = 2^e * (2 * (2^j * q)) := by
        have t : 2^e * (2 * (2^k * u) + 1) = 2^d * u + 2^e := by rw [hD]; ring
        rw [t, key, hK]; ring
      have c := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^e) eq1
      omega
  have hu8 : u % 8 = 7 := by
    obtain ⟨j, hK⟩ : ∃ j, (1099511627776 : ℕ) = 2^e * (8 * 2^j) := by
      refine ⟨37 - e, ?_⟩
      have e40 : e + (37 - e + 3) = 40 := by omega
      calc (1099511627776 : ℕ) = 2^40 := by norm_num
        _ = 2^(e + (37 - e + 3)) := by rw [e40]
        _ = 2^e * (8 * 2^(37 - e)) := by rw [pow_add, pow_add]; ring
    rw [hde] at key
    have eq1 : 2^e * (u + 1) = 2^e * (8 * (2^j * q)) := by
      have t : 2^e * (u + 1) = 2^e * u + 2^e := by ring
      rw [t, key, hK]; ring
    have c := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^e) eq1
    omega
  obtain ⟨p0, p1⟩ := three_pow_mod D
  have hs : 3^D * u % 8 = 3^D % 8 * (u % 8) % 8 := Nat.mul_mod _ _ _
  rw [hu8] at hs
  obtain ⟨g', hg'⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  have hp : 2^g * v = 4 * (2^g' * v) := by rw [hg', pow_add]; ring
  rw [hp] at shape
  rcases Nat.mod_two_eq_zero_or_one D with par | par
  · exfalso
    rw [p0 par] at hs
    omega
  · rw [p1 par] at hs
    refine ⟨hde, ?_, by omega⟩
    by_contra hne
    obtain ⟨g'', hg''⟩ : ∃ g'', g' = g'' + 1 := ⟨g' - 1, by omega⟩
    have hq : 2^g' * v = 2 * (2^g'' * v) := by rw [hg'', pow_succ]; ring
    rw [hq] at shape
    omega

#print axioms charge_class_only_clock_two
end CollatzConjecture.TriplingDyadicChargeClass
