import Mathlib.Tactic

namespace CollatzConjecture.RegistrationExclusion32768

/-- The registration class `28722 mod 32768` reduces to
`50 mod 128`. -/
theorem registration_residue_mod128 {x : ℕ}
    (hx : x % 32768 = 28722) : x % 128 = 50 := by
  have h : x % 128 = (x % 32768) % 128 := by
    rw [Nat.mod_mod_of_dvd x (by norm_num : 128 ∣ 32768)]
  rw [hx] at h
  omega

/-- Exclusion: if a gate set of residues mod `128` does not
contain `50`, no element of the registration class
`28722 mod 32768` lies in the gate.  Gate residues are an
explicit hypothesis; this is the zero-LowDonors interface. -/
theorem registration_excluded_from_gate {x : ℕ} {G : Finset ℕ}
    (hx : x % 32768 = 28722) (hG : 50 ∉ G) :
    x % 128 ∉ G := by
  rw [registration_residue_mod128 hx]
  exact hG

/-- Lower isolation: the least nonnegative representative of
the registration class is `28722` itself; there is no smaller
donor in the class. -/
theorem registration_lower_isolation {x : ℕ}
    (hx : x % 32768 = 28722) : 28722 ≤ x := by
  by_contra h
  push_neg at h
  rw [Nat.mod_eq_of_lt (by omega : x < 32768)] at hx
  omega

/-- Tariff form: any tariff function bounded below by `2^30`
on the registration class (explicit hypothesis) charges at
least `2^30` to every class member. -/
theorem registration_tariff_ge {x : ℕ} {tariff : ℕ → ℕ}
    (hx : x % 32768 = 28722)
    (htariff : ∀ y, y % 32768 = 28722 → 2 ^ 30 ≤ tariff y) :
    2 ^ 30 ≤ tariff x :=
  htariff x hx

end CollatzConjecture.RegistrationExclusion32768
