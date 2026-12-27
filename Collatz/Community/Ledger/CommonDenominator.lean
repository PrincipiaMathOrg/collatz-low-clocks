import Mathlib.Tactic

/-!
# Common reduced denominator for closed words: rotation core

Abstract core of the common-denominator statement: for a closed word
with denominator `D = 2^s - 3^k > 0` (`s ≥ 1`, so `D` is odd) and
numerator `C(w)`, a rotation of the word replaces `C` by
`C' = 2^a * C + m * D` for some `a, m`. Since `D` is odd,
`gcd(C', D) = gcd(C, D)`; hence the reduced denominator
`D' = D / gcd(C, D)` is the same at every rotation, and integrality
`D ∣ C` is all-or-nothing across rotations. Repetition is the same
shape with `C` replaced by a multiple-of-`D` shift.

Scope: the word-level definitions of `C(w)`, block-start valuations
`v₂(u_i) = L_i + 1`, and the prescribed-denominator cycle equivalence
are inputs not formalized here; no LMN/subspace input is used.
-/

namespace CollatzConjecture.CommonDenominator

/-- `D = 2^s - 3^k` is odd when `s ≥ 1` and `3^k < 2^s`. -/
theorem D_odd {s k : ℕ} (hs : 1 ≤ s) (h : 3 ^ k < 2 ^ s) :
    Odd (2 ^ s - 3 ^ k) := by
  rw [Nat.odd_iff]
  have h2 : 2 ^ s % 2 = 0 := by
    obtain ⟨t, ht⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [ht, pow_succ]
    omega
  have h3 : 3 ^ k % 2 = 1 := by
    have hodd : Odd (3 ^ k) := Odd.pow (by decide)
    exact Nat.odd_iff.mp hodd
  omega

/-- Rotation invariance of the gcd: if `D` is odd and
`C' = 2^a * C + m * D`, then `gcd(C', D) = gcd(C, D)`. -/
theorem gcd_rotation {C D a m : ℕ} (hD : Odd D) :
    Nat.gcd (2 ^ a * C + m * D) D = Nat.gcd C D := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · -- gcd(C', D) ∣ C
      have hgD : Nat.gcd (2 ^ a * C + m * D) D ∣ D := Nat.gcd_dvd_right _ _
      have hgC' : Nat.gcd (2 ^ a * C + m * D) D ∣ 2 ^ a * C + m * D :=
        Nat.gcd_dvd_left _ _
      have hg2C : Nat.gcd (2 ^ a * C + m * D) D ∣ 2 ^ a * C := by
        have h1 : Nat.gcd (2 ^ a * C + m * D) D ∣ m * D :=
          Dvd.dvd.mul_left hgD m
        have := Nat.dvd_sub hgC' h1
        simpa using this
      have hcop : Nat.Coprime (Nat.gcd (2 ^ a * C + m * D) D) (2 ^ a) := by
        apply Nat.Coprime.pow_right
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (fun hdvd => by
            obtain ⟨u, hu⟩ := hdvd
            have hodd := Odd.of_dvd_nat hD hgD
            obtain ⟨v, hv⟩ := hodd
            omega)).symm
      exact hcop.dvd_of_dvd_mul_left hg2C
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · exact dvd_add (Dvd.dvd.mul_left (Nat.gcd_dvd_left C D) _)
        (Dvd.dvd.mul_left (Nat.gcd_dvd_right C D) m)
    · exact Nat.gcd_dvd_right C D

/-- The reduced denominator `D / gcd(C, D)` is rotation-invariant. -/
theorem reduced_denominator_rotation {C D a m : ℕ} (hD : Odd D) :
    D / Nat.gcd (2 ^ a * C + m * D) D = D / Nat.gcd C D := by
  rw [gcd_rotation hD]

/-- Integrality is all-or-nothing across rotations:
`D ∣ 2^a * C + m * D ↔ D ∣ C` for odd `D`. -/
theorem integrality_rotation {C D a m : ℕ} (hD : Odd D) :
    D ∣ 2 ^ a * C + m * D ↔ D ∣ C := by
  constructor
  · intro h
    have h2C : D ∣ 2 ^ a * C := by
      have h1 : D ∣ m * D := Dvd.intro_left m rfl
      have := Nat.dvd_sub h h1
      simpa using this
    have hcop : Nat.Coprime D (2 ^ a) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (fun hdvd => by
          obtain ⟨u, hu⟩ := hdvd
          obtain ⟨v, hv⟩ := hD
          omega)).symm
    exact hcop.dvd_of_dvd_mul_left h2C
  · intro h
    exact dvd_add (Dvd.dvd.mul_left h _) (Dvd.intro_left m rfl)

/-- Repetition form: shifting `C` by a multiple of `D` (and scaling by
a power of two) preserves gcd, reduced denominator, and integrality. -/
theorem repetition_invariant {C D a m : ℕ} (hD : Odd D) :
    Nat.gcd (2 ^ a * C + m * D) D = Nat.gcd C D ∧
      (D ∣ 2 ^ a * C + m * D ↔ D ∣ C) :=
  ⟨gcd_rotation hD, integrality_rotation hD⟩

end CollatzConjecture.CommonDenominator
