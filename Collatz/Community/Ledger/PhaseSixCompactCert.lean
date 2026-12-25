import Collatz.Community.Ledger.PhaseSixCompactRowFour

/-!
# Phase-six compact certificate (note `n-58bacb8fcf`): every exponent address is covered

Part `lean-56fafdd2b4a0`. Definitions and rows 0-3 are in `PhaseSixCompactDefs`, row 4 in
`PhaseSixCompactRowFour`; here rows 5-10 and the final statements `phaseSix_cover` and
`phaseSix_orbit_contact`.
-/

namespace CollatzConjecture.PhaseSixCompactCert

open Function TowerJumpIsCollatz

theorem pow_period : (3 : ℕ) ^ 32768 % 131072 = 1 := by decide +kernel

theorem pow_period_shift (A q : ℕ) : 3 ^ (A + 32768 * q) % 131072 = 3 ^ A % 131072 := by
  have h1 : ((3 : ℕ) ^ 32768) ^ q % 131072 = 1 := by
    rw [Nat.pow_mod, pow_period, one_pow]; norm_num
  rw [pow_add, pow_mul, Nat.mul_mod, h1, mul_one, Nat.mod_mod]

/-- From the 4096 checked ratios of a row to every exponent `E ≡ s (mod 8)`. -/
theorem cover_all (r s : ℕ) {l : List (ℕ × ℕ)}
    (hc : coverRange r l 4096 (3 ^ s % 131072) = true) (E : ℕ) (hE : E % 8 = s) :
    ∃ p ∈ l, terminal r (3 * p.2 * 3 ^ E % 131072) = true := by
  have hE' : E = s + 8 * (E / 8 % 4096) + 32768 * (E / 8 / 4096) := by omega
  have hcov := coverRange_spec r l 4096 s hc (E / 8 % 4096) (by omega)
  rw [← pow_period_shift (s + 8 * (E / 8 % 4096)) (E / 8 / 4096), ← hE'] at hcov
  unfold covers at hcov
  obtain ⟨p, hp, ht⟩ := List.any_eq_true.mp hcov
  have ht' : terminal r (3 * p.2 * (3 ^ E % 131072) % 131072) = true := ht
  rw [Nat.mul_mod_mod] at ht'
  exact ⟨p, hp, ht'⟩

/-- The same from eight checked blocks of 512 ratios. -/
theorem cover_all8 (r s : ℕ) {l : List (ℕ × ℕ)}
    (hc : ∀ c, c < 8 → coverRange r l 512 (3 ^ (s + 4096 * c) % 131072) = true)
    (E : ℕ) (hE : E % 8 = s) :
    ∃ p ∈ l, terminal r (3 * p.2 * 3 ^ E % 131072) = true := by
  have hE' : E = s + 4096 * (E / 8 % 4096 / 512) + 8 * (E / 8 % 4096 % 512) +
      32768 * (E / 8 / 4096) := by omega
  have hcov := coverRange_spec r l 512 (s + 4096 * (E / 8 % 4096 / 512))
    (hc _ (by omega)) (E / 8 % 4096 % 512) (by omega)
  rw [← pow_period_shift (s + 4096 * (E / 8 % 4096 / 512) + 8 * (E / 8 % 4096 % 512))
    (E / 8 / 4096), ← hE'] at hcov
  unfold covers at hcov
  obtain ⟨p, hp, ht⟩ := List.any_eq_true.mp hcov
  have ht' : terminal r (3 * p.2 * (3 ^ E % 131072) % 131072) = true := ht
  rw [Nat.mul_mod_mod] at ht'
  exact ⟨p, hp, ht'⟩

theorem cover5 : coverRange 5 (ps 5) 4096 (3 ^ 5 % 131072) = true := by decide +kernel

theorem cover6 : coverRange 6 (ps 6) 4096 (3 ^ 0 % 131072) = true := by decide +kernel

theorem cover7 : coverRange 7 (ps 7) 4096 (3 ^ 3 % 131072) = true := by decide +kernel

theorem cover8 : coverRange 8 (ps 8) 4096 (3 ^ 6 % 131072) = true := by decide +kernel

theorem cover9 : coverRange 9 (ps 9) 4096 (3 ^ 1 % 131072) = true := by decide +kernel

theorem cover10 : coverRange 10 (ps 10) 4096 (3 ^ 4 % 131072) = true := by decide +kernel

/-- **Every exponent address is covered.** For `r < 11` and every `E ≡ -2 - 5 r (mod 8)` some listed
pair passes the direct test and gives the terminal contact at `z = 3 w 3^E mod 2^17`. -/
theorem phaseSix_cover (r E : ℕ) (hr : r < 11) (hE : E % 8 = (6 + 3 * r) % 8) :
    ∃ p ∈ ps r, dtest p = true ∧ terminal r (3 * p.2 * 3 ^ E % 131072) = true := by
  have key : ∃ p ∈ ps r, terminal r (3 * p.2 * 3 ^ E % 131072) = true := by
    interval_cases r
    · exact cover_all8 0 6 cover0 E (by omega)
    · exact cover_all 1 1 cover1 E (by omega)
    · exact cover_all 2 4 cover2 E (by omega)
    · exact cover_all 3 7 cover3 E (by omega)
    · exact cover_all8 4 2 cover4 E (by omega)
    · exact cover_all 5 5 cover5 E (by omega)
    · exact cover_all 6 0 cover6 E (by omega)
    · exact cover_all 7 3 cover7 E (by omega)
    · exact cover_all 8 6 cover8 E (by omega)
    · exact cover_all 9 1 cover9 E (by omega)
    · exact cover_all 10 4 cover10 E (by omega)
  obtain ⟨p, hp, ht⟩ := key
  exact ⟨p, hp, List.all_eq_true.mp (direct_ok r hr) p hp, ht⟩

/-- **Orbit form.** For `r < 11` and every `E ≡ -2 - 5 r (mod 8)` there are `17 ≤ K ≤ 23` and an odd
`b < 2^K` with: the direct contact `T^K (243 w - 1) = T^K (w - 1)` for every `w ≡ b (mod 2^K)`, and the
terminal contact `T^(r+21) (16 v - 17) = T^(r+17) (27 v - 17)` for `v = 2^r Z`, for every
`Z ≥ 2^17` with `Z ≡ 3 b 3^E (mod 2^17)`. -/
theorem phaseSix_orbit_contact (r E : ℕ) (hr : r < 11) (hE : E % 8 = (6 + 3 * r) % 8) :
    ∃ K b, 17 ≤ K ∧ K ≤ 23 ∧ b % 2 = 1 ∧ b < 2 ^ K ∧
      (∀ t, shortcutStep^[K] (243 * (b + 2 ^ K * t) - 1) = shortcutStep^[K] (b + 2 ^ K * t - 1)) ∧
      (∀ t, shortcutStep^[r + 21] (16 * (2 ^ r * (131072 + 3 * b * 3 ^ E % 131072 + 131072 * t)) - 17) =
        shortcutStep^[r + 17] (27 * (2 ^ r * (131072 + 3 * b * 3 ^ E % 131072 + 131072 * t)) - 17)) := by
  obtain ⟨p, _, hd, ht⟩ := phaseSix_cover r E hr hE
  simp only [dtest, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hd
  exact ⟨p.1, p.2, h1, h2, h3, h4, direct_contact p.1 p.2 (by omega) h5,
    terminal_contact r _ ht⟩

end CollatzConjecture.PhaseSixCompactCert
