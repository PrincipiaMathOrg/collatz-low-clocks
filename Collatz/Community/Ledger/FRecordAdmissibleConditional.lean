/-!
Conditional F admissibility (part `lean-6c7ae13b15d1`).

Abstract arithmetic core only: for `D k = D0 + Ds * k` and
`B k = B0 + Bs * k` with `D0 % 576 = 82`, `Ds % 576 = 0`,
`0 < D0`, `D0 < 2^35 * B0`, and `Ds ≤ 2^35 * Bs`, every `k`
satisfies positivity, `D k % 9 = 1`, and the weight/fee
inequality `2^30 * D k < 2^65 * B k`.  The Shield package for
`D k`, the price identity `price d = 2^30` on Shield inputs with
`d % 576 = 82`, and the caller price bound `2^65 ≤ callerPrice`
enter only as explicit hypotheses; Shield construction, the
ray-15 identification, and caller facts are not proved here.
-/

namespace FRecordAdmissibleConditional

/-- Coefficientwise bound: strict at the constant coefficient and
non-strict at the slope coefficient give the strict bound at
every `k`. -/
theorem coeff_lt {D0 Ds B0 Bs k : Nat}
    (h0 : D0 < 2 ^ 35 * B0) (hs : Ds ≤ 2 ^ 35 * Bs) :
    D0 + Ds * k < 2 ^ 35 * (B0 + Bs * k) := by
  have h1 : Ds * k ≤ (2 ^ 35 * Bs) * k := Nat.mul_le_mul_right k hs
  have h2 : (2 ^ 35 * Bs) * k = 2 ^ 35 * (Bs * k) := Nat.mul_assoc _ _ _
  have h3 : 2 ^ 35 * (B0 + Bs * k) = 2 ^ 35 * B0 + 2 ^ 35 * (Bs * k) := Nat.left_distrib _ _ _
  omega

/-- Coefficientwise equivalence form: the bound at every `k`
follows from the two coefficient bounds, and the `k = 0` instance
recovers the constant-coefficient bound. -/
theorem coeffwise {D0 Ds B0 Bs : Nat}
    (h0 : D0 < 2 ^ 35 * B0) (hs : Ds ≤ 2 ^ 35 * Bs) :
    (∀ k, D0 + Ds * k < 2 ^ 35 * (B0 + Bs * k)) ∧ D0 < 2 ^ 35 * B0 :=
  ⟨fun k => coeff_lt h0 hs, h0⟩

theorem d_pos {D0 Ds k : Nat} (hD0 : 0 < D0) : 0 < D0 + Ds * k := by
  omega

theorem d_mod_nine {D0 Ds k : Nat}
    (h0 : D0 % 576 = 82) (hs : Ds % 576 = 0) :
    (D0 + Ds * k) % 9 = 1 := by
  have h9 : 9 ∣ 576 := by decide
  have e0 : D0 % 9 = 82 % 9 := by
    have := Nat.mod_mod_of_dvd D0 h9
    omega
  have es : Ds % 9 = 0 := by
    have := Nat.mod_mod_of_dvd Ds h9
    omega
  obtain ⟨p, hp⟩ : ∃ p, D0 = 576 * p + 82 := ⟨D0 / 576, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, Ds = 576 * q := ⟨Ds / 576, by omega⟩
  rw [hp, hq]
  have h1 : (576 * p + 82 + 576 * q * k) = 9 * (64 * p + 64 * (q * k) + 9) + 1 := by
    have e : 576 * q * k = 576 * (q * k) := Nat.mul_assoc _ _ _
    omega
  rw [h1]
  omega

theorem fee_lt {D0 Ds B0 Bs k : Nat}
    (h0 : D0 < 2 ^ 35 * B0) (hs : Ds ≤ 2 ^ 35 * Bs) :
    2 ^ 30 * (D0 + Ds * k) < 2 ^ 65 * (B0 + Bs * k) := by
  have h := coeff_lt (k := k) h0 hs
  have hmul : 2 ^ 30 * (D0 + Ds * k) < 2 ^ 30 * (2 ^ 35 * (B0 + Bs * k)) :=
    (Nat.mul_lt_mul_left (show 0 < 2 ^ 30 by decide)).mpr h
  have heq : 2 ^ 30 * (2 ^ 35 * (B0 + Bs * k)) = 2 ^ 65 * (B0 + Bs * k) := by
    rw [show (65 : Nat) = 30 + 35 from rfl, Nat.pow_add, Nat.mul_assoc]
  omega

/-- Full conditional package: Shield and price facts are explicit
hypotheses; the arithmetic conclusions hold for every `k`. -/
theorem admissible {D0 Ds B0 Bs callerPrice : Nat}
    {Shield : Nat → Prop} {price : Nat → Nat}
    (hmod0 : D0 % 576 = 82) (hmods : Ds % 576 = 0)
    (hD0 : 0 < D0) (h0 : D0 < 2 ^ 35 * B0) (hs : Ds ≤ 2 ^ 35 * Bs)
    (hshield : ∀ k, Shield (D0 + Ds * k))
    (hprice : ∀ d, d % 576 = 82 → Shield d → price d = 2 ^ 30)
    (hcaller : 2 ^ 65 ≤ callerPrice) :
    ∀ k, 0 < D0 + Ds * k ∧ (D0 + Ds * k) % 9 = 1 ∧
      2 ^ 30 * (D0 + Ds * k) < 2 ^ 65 * (B0 + Bs * k) ∧
      Shield (D0 + Ds * k) ∧ 2 ^ 65 ≤ callerPrice := by
  intro k
  exact ⟨d_pos hD0, d_mod_nine hmod0 hmods, fee_lt h0 hs, hshield k, hcaller⟩

/-- The price identity applies at any Shield input in the
`82 mod 576` class, in particular giving the `2^30` fee factor. -/
theorem price_eq {Shield : Nat → Prop} {price : Nat → Nat} {d : Nat}
    (hprice : ∀ d, d % 576 = 82 → Shield d → price d = 2 ^ 30)
    (hmod : d % 576 = 82) (hsh : Shield d) : price d = 2 ^ 30 :=
  hprice d hmod hsh

#print axioms coeff_lt
#print axioms d_mod_nine
#print axioms fee_lt
#print axioms admissible

end FRecordAdmissibleConditional
