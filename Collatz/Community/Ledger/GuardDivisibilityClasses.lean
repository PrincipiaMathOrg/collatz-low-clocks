import Mathlib

namespace CollatzConjecture.GuardDivisibilityClasses

/-- First Guard divisibility class: `64 ∣ 46 + 162*h` holds exactly for
`h ≡ 25 (mod 32)`. Writing `h = 32*q + r` absorbs the `q`-part into a
multiple of `64` (since `162*32 = 5184 = 64*81`), leaving finitely many
residues `r < 32`, of which only `r = 25` works. -/
theorem dvd64_iff (h : ℕ) : 64 ∣ 46 + 162 * h ↔ h % 32 = 25 := by
  obtain ⟨q, r, hr, hh⟩ : ∃ q r : ℕ, r < 32 ∧ h = 32 * q + r :=
    ⟨h / 32, h % 32, Nat.mod_lt _ (by norm_num), by omega⟩
  subst hh
  have hmod : (32 * q + r) % 32 = r := by omega
  rw [hmod]
  have hexp : 46 + 162 * (32 * q + r) = (46 + 162 * r) + 5184 * q := by ring
  rw [hexp]
  have hq : 64 ∣ 5184 * q := ⟨81 * q, by ring⟩
  have hkey : (64 ∣ 46 + 162 * r) ↔ r = 25 := by
    interval_cases r <;> decide
  constructor
  · intro hd
    obtain ⟨t, ht⟩ := hd
    have h1 : 46 + 162 * r = 64 * (t - 81 * q) := by omega
    exact hkey.mp ⟨t - 81 * q, h1⟩
  · intro hr25
    exact dvd_add (hkey.mpr hr25) hq

/-- Second Guard divisibility class: `128 ∣ 56 + 216*h` holds exactly for
`h ≡ 11 (mod 16)`. Writing `h = 16*q + r` absorbs the `q`-part into a
multiple of `128` (since `216*16 = 3456 = 128*27`), leaving finitely many
residues `r < 16`, of which only `r = 11` works. -/
theorem dvd128_iff (h : ℕ) : 128 ∣ 56 + 216 * h ↔ h % 16 = 11 := by
  obtain ⟨q, r, hr, hh⟩ : ∃ q r : ℕ, r < 16 ∧ h = 16 * q + r :=
    ⟨h / 16, h % 16, Nat.mod_lt _ (by norm_num), by omega⟩
  subst hh
  have hmod : (16 * q + r) % 16 = r := by omega
  rw [hmod]
  have hexp : 56 + 216 * (16 * q + r) = (56 + 216 * r) + 3456 * q := by ring
  rw [hexp]
  have hq : 128 ∣ 3456 * q := ⟨27 * q, by ring⟩
  have hkey : (128 ∣ 56 + 216 * r) ↔ r = 11 := by
    interval_cases r <;> decide
  constructor
  · intro hd
    obtain ⟨t, ht⟩ := hd
    have h1 : 56 + 216 * r = 128 * (t - 27 * q) := by omega
    exact hkey.mp ⟨t - 27 * q, h1⟩
  · intro hr11
    exact dvd_add (hkey.mpr hr11) hq

/-- Combined Guard classes: both divisibility conditions hold exactly when
`h % 32 = 25` and `h % 16 = 11`. -/
theorem guard_classes_iff (h : ℕ) :
    (64 ∣ 46 + 162 * h ∧ 128 ∣ 56 + 216 * h) ↔ h % 32 = 25 ∧ h % 16 = 11 := by
  rw [dvd64_iff, dvd128_iff]

end CollatzConjecture.GuardDivisibilityClasses
