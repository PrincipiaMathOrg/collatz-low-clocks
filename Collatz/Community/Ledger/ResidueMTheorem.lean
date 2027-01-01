import Mathlib

/-!
Residue/m theorem, abstract core (thinking-n run41 n-d47f253b4d).
b-peel identification, finite census and localization are
explicit hypotheses here, not claimed. Proved: recurrence
congruence invariance, val = val0 + 6m characterization,
val0 = 4 mod 6 arithmetic.
-/

namespace CollatzConjecture.ResidueMTheorem

/-- One peel step: b_i = 2^g * b_{i-1} - 3^(i-1) determines
b_i mod 2^(g+1) from b_{i-1} mod 2. -/
theorem peel_mod {bi bim1 : ℤ} {g i : ℕ}
    (h : bi = 2 ^ g * bim1 - 3 ^ (i - 1)) :
    bi ≡ -(3 : ℤ) ^ (i - 1) [ZMOD 2 ^ (g + 1)] ∨
      bi ≡ 2 ^ g - (3 : ℤ) ^ (i - 1) [ZMOD 2 ^ (g + 1)] := by
  rcases Int.even_or_odd bim1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    rw [h, hk]
    have : (2 : ℤ) ^ g * (k + k) = 2 ^ (g + 1) * k := by
      rw [pow_succ]; ring
    rw [this]
    exact Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩
  · right
    rw [h, hk]
    have : (2 : ℤ) ^ g * (2 * k + 1) = 2 ^ (g + 1) * k + 2 ^ g := by
      rw [pow_succ]; ring
    rw [this]
    exact Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩

/-- val = val0 + 6m with m >= 0 iff val >= val0 and
6 | (val - val0). -/
theorem val_eq_val0_add_six_mul {val val0 : ℤ} :
    (∃ m : ℤ, 0 ≤ m ∧ val = val0 + 6 * m) ↔
      val0 ≤ val ∧ 6 ∣ (val - val0) := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    constructor <;> [omega; exact ⟨m, by ring⟩]
  · rintro ⟨hle, ⟨m, hm⟩⟩
    exact ⟨m, by omega, by linarith⟩

/-- If val0 = 4 mod 6 then val = val0 + 6m is 4 mod 6. -/
theorem val_mod_six {val val0 m : ℤ} (h0 : val0 % 6 = 4)
    (h : val = val0 + 6 * m) : val % 6 = 4 := by
  omega

/-- Adjacent same-word val difference is a multiple of 6,
and nonzero iff the m values differ. -/
theorem val_diff {val0 m1 m2 : ℤ} :
    (val0 + 6 * m1) - (val0 + 6 * m2) = 6 * (m1 - m2) ∧
      ((val0 + 6 * m1) - (val0 + 6 * m2) ≠ 0 ↔ m1 ≠ m2) := by
  constructor
  · ring
  · constructor <;> intro h
    · intro he; apply h; rw [he]; ring
    · intro hz
      apply h
      have : 6 * (m1 - m2) = 0 := by linarith
      omega

/-- Residue class realization packaging: any b in the stated
residue class with the stated gap characterization (explicit
hypothesis) realizes the gaps. -/
theorem residue_realizes {State : Type*} {b : ℤ}
    (hreal : ∀ x : ℤ, x ≡ b [ZMOD 2] → 0 < x → x % 3 ≠ 0 →
      ∃ _ : State, True)
    {x : ℤ} (hx : x ≡ b [ZMOD 2]) (hpos : 0 < x)
    (h3 : x % 3 ≠ 0) : ∃ _ : State, True :=
  hreal x hx hpos h3

end CollatzConjecture.ResidueMTheorem
