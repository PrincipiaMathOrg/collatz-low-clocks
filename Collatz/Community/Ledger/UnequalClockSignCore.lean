import Collatz.Community.Ledger.UnequalClockExtremeCore

/- Unequal-clock grid exclusion, tenth
   slice (lean-aca38d59d447): sign
   combinations. With
   `x + 1 = 2^a * 3^b * w`, `w` odd,
   `3` not dividing `w`: parity and
   3-divisibility of `x + 1` determine
   exactly whether `a, b` vanish; if
   `a + b` is in `{E - 1, E}` with
   `E >= 2` the exponents are not both
   zero, so `x + 1` is even or divisible
   by 3; and each single factor
   `2^a`, `3^b`, `w` is at most `x + 1`.
   NOT proved: upper-arm vertex list,
   classification derivation, grid
   instantiation; explicit inputs. -/

namespace UnequalClockSignCore

/-- Four sign combinations. -/
theorem sign_combos {x a b w : Nat}
    (hx : x + 1 = 2 ^ a * 3 ^ b * w)
    (hw : Odd w) (hw3 : ¬ 3 ∣ w) :
    (Even (x + 1) ∧ 3 ∣ x + 1 ↔
      1 ≤ a ∧ 1 ≤ b) ∧
    (Even (x + 1) ∧ ¬ 3 ∣ x + 1 ↔
      1 ≤ a ∧ b = 0) ∧
    (¬ Even (x + 1) ∧ 3 ∣ x + 1 ↔
      a = 0 ∧ 1 ≤ b) ∧
    (¬ Even (x + 1) ∧ ¬ 3 ∣ x + 1 ↔
      a = 0 ∧ b = 0) := by
  have he := UnequalClockClassCore.even_iff hx hw
  have h3 := UnequalClockClassCore.three_dvd_iff hx hw3
  refine ⟨⟨fun h => ⟨he.mp h.1, h3.mp h.2⟩,
      fun h => ⟨he.mpr h.1, h3.mpr h.2⟩⟩,
    ⟨fun h => ⟨he.mp h.1, by
        by_contra hb
        exact h.2 (h3.mpr (by omega))⟩,
      fun h => ⟨he.mpr h.1, by
        intro hd
        have := h3.mp hd
        omega⟩⟩,
    ⟨fun h => ⟨by
        by_contra ha
        exact h.1 (he.mpr (by omega)),
        h3.mp h.2⟩,
      fun h => ⟨by
        intro hev
        have := he.mp hev
        omega, h3.mpr h.2⟩⟩,
    ⟨fun h => ⟨by
        by_contra ha
        exact h.1 (he.mpr (by omega)), by
        by_contra hb
        exact h.2 (h3.mpr (by omega))⟩,
      fun h => ⟨by
        intro hev
        have := he.mp hev
        omega, by
        intro hd
        have := h3.mp hd
        omega⟩⟩⟩

/-- Large E forces a sign: even or
    divisible by 3. -/
theorem sign_of_large_E {x a b w E : Nat}
    (hx : x + 1 = 2 ^ a * 3 ^ b * w)
    (hw : Odd w) (hw3 : ¬ 3 ∣ w)
    (hsum : a + b = E - 1 ∨ a + b = E)
    (hE : 2 ≤ E) :
    Even (x + 1) ∨ 3 ∣ x + 1 := by
  by_contra h
  have h1 : ¬ Even (x + 1) :=
    fun he => h (Or.inl he)
  have h2 : ¬ 3 ∣ x + 1 :=
    fun hd => h (Or.inr hd)
  have htriv :=
    UnequalClockExtremeCore.trivial_of_odd_not_three
      hx hw hw3 hsum h1 h2
  omega

/-- Single-factor bounds. -/
theorem factor_bounds {x a b w : Nat}
    (hx : x + 1 = 2 ^ a * 3 ^ b * w)
    (hw : 1 ≤ w) :
    2 ^ a ≤ x + 1 ∧ 3 ^ b ≤ x + 1 ∧
      w ≤ x + 1 := by
  have hfac := UnequalClockExtremeCore.factor_le hx hw
  have h2 : 1 ≤ (2 : Nat) ^ a :=
    Nat.one_le_pow a 2 (by norm_num)
  have h3 : 1 ≤ (3 : Nat) ^ b :=
    Nat.one_le_pow b 3 (by norm_num)
  refine ⟨le_trans ?_ hfac, le_trans ?_ hfac, ?_⟩
  · calc 2 ^ a = 2 ^ a * 1 := by ring
      _ ≤ 2 ^ a * 3 ^ b :=
          Nat.mul_le_mul_left _ h3
  · calc 3 ^ b = 1 * 3 ^ b := by ring
      _ ≤ 2 ^ a * 3 ^ b :=
          Nat.mul_le_mul_right _ h2
  · rw [hx]
    have hpos : 1 ≤ 2 ^ a * 3 ^ b :=
      Nat.mul_pos (by omega) (by omega)
    calc w = 1 * w := by ring
      _ ≤ (2 ^ a * 3 ^ b) * w :=
          Nat.mul_le_mul_right _ hpos

/-- Package with derivation explicit. -/
theorem package {x a b w E : Nat}
    (hx : x + 1 = 2 ^ a * 3 ^ b * w)
    (hw : Odd w) (hw3 : ¬ 3 ∣ w)
    (hsum : a + b = E - 1 ∨ a + b = E)
    (hE : 2 ≤ E)
    (upperArm derivation : Prop)
    (hu : upperArm) (hd : derivation) :
    upperArm ∧ derivation ∧
      (Even (x + 1) ∨ 3 ∣ x + 1) :=
  ⟨hu, hd, sign_of_large_E hx hw hw3 hsum hE⟩

end UnequalClockSignCore
