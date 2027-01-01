import Collatz.Community.Ledger.UnequalClockParityCore

/- Unequal-clock grid exclusion, eighth
   slice (lean-aca38d59d447):
   classification exponent-sum arithmetic.
   If a meeting forces `x + 1 = 2^a * 3^b
   * w` with `a + b` in `{E - 1, E}` and
   `3` not dividing `w`, then: each of
   `a, b` is at most `E`; `x + 1` is even
   iff `a >= 1`; `3` divides `x + 1` iff
   `b >= 1`; and the two cases are
   disjoint and exhaustive. NOT proved:
   upper-arm vertex list, derivation of
   the classification, grid instantiation;
   explicit remaining inputs. -/

namespace UnequalClockClassCore

/-- Exponent bounds from the sum cases. -/
theorem exponent_bounds {a b E : Nat}
    (h : a + b = E - 1 ∨ a + b = E) :
    a ≤ E ∧ b ≤ E := by
  rcases h with h | h <;> omega

/-- The two sum cases are disjoint when
    `E >= 1`. -/
theorem cases_disjoint {a b E : Nat}
    (hE : 1 ≤ E) :
    ¬ (a + b = E - 1 ∧ a + b = E) := by
  rintro ⟨h1, h2⟩
  omega

/-- `x + 1` even iff `a >= 1` (w odd not
    needed for forward; backward uses
    `3^b * w` odd when `w` odd). -/
theorem even_iff {x a b w : Nat}
    (hx : x + 1 = 2 ^ a * 3 ^ b * w)
    (hw : Odd w) :
    Even (x + 1) ↔ 1 ≤ a := by
  constructor
  · intro hev
    by_contra ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [pow_zero, one_mul] at hx
    obtain ⟨c, hc⟩ := hev
    have hodd : Odd (x + 1) := by
      rw [hx]
      exact Odd.mul (Odd.pow (by decide)) hw
    obtain ⟨f, hf⟩ := hodd
    omega
  · intro ha
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 :=
      ⟨a - 1, by omega⟩
    rw [hx, pow_succ]
    exact ⟨2 ^ m * 3 ^ b * w, by ring⟩

/-- `3 ∣ x + 1` iff `b >= 1`, given
    `3 ∤ w`. -/
theorem three_dvd_iff {x a b w : Nat}
    (hx : x + 1 = 2 ^ a * 3 ^ b * w)
    (hw : ¬ 3 ∣ w) :
    3 ∣ x + 1 ↔ 1 ≤ b := by
  constructor
  · intro hdvd
    by_contra hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp only [pow_zero, mul_one] at hx
    rw [hx] at hdvd
    have hcop : Nat.Coprime 3 (2 ^ a) := by
      apply Nat.Coprime.pow_right
      norm_num
    exact hw (hcop.dvd_of_dvd_mul_left hdvd)
  · intro hb
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 :=
      ⟨b - 1, by omega⟩
    rw [hx, pow_succ]
    exact ⟨2 ^ a * 3 ^ m * w, by ring⟩

/-- Package with upper-arm/classification
    derivation explicit. -/
theorem package {x a b w E : Nat}
    (hx : x + 1 = 2 ^ a * 3 ^ b * w)
    (hsum : a + b = E - 1 ∨ a + b = E)
    (upperArm derivation : Prop)
    (hu : upperArm) (hd : derivation) :
    upperArm ∧ derivation ∧
      a ≤ E ∧ b ≤ E :=
  ⟨hu, hd, (exponent_bounds hsum).1,
    (exponent_bounds hsum).2⟩

end UnequalClockClassCore
