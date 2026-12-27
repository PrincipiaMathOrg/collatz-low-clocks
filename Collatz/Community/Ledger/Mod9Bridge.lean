import Mathlib

/-!
Mod-9 bridge: write `3c+1 = 2^e · m`.  Since `2` has order `6` mod `9` and
`3c+1 ≡ 1, 4, 7 (mod 9)` for `c ≡ 0, 1, 2 (mod 3)`, the step lands on
`m ≡ 1 (mod 9)` exactly when `e ≡ 2·(c mod 3) (mod 6)`.  Applied with
`e = v₂(3c+1)`, `m = (3c+1)/2^e` this decides whether one (odd) shortcut step
lands `1 mod 9`.
-/

namespace CollatzConjecture.Mod9Bridge

theorem pow_two_mod_nine (e : ℕ) : 2 ^ e % 9 = 2 ^ (e % 6) % 9 := by
  have h64 : ∀ q : ℕ, 64 ^ q % 9 = 1 := by intro q; rw [Nat.pow_mod]; norm_num
  have he : 2 ^ e = 64 ^ (e / 6) * 2 ^ (e % 6) := by
    calc 2 ^ e = 2 ^ (6 * (e / 6) + e % 6) := by rw [Nat.div_add_mod]
      _ = 64 ^ (e / 6) * 2 ^ (e % 6) := by rw [pow_add, pow_mul]; norm_num
  rw [he, Nat.mul_mod, h64, one_mul, Nat.mod_mod]

theorem bridge (c e m : ℕ) (h : 3 * c + 1 = 2 ^ e * m) :
    m % 9 = 1 ↔ e % 6 = 2 * (c % 3) := by
  have key : (3 * c + 1) % 9 = (2 ^ (e % 6) % 9 * (m % 9)) % 9 := by
    rw [h, Nat.mul_mod, pow_two_mod_nine]
  obtain ⟨r, hr, hre⟩ : ∃ r, r < 6 ∧ e % 6 = r := ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
  rw [hre] at key ⊢
  have hm : m % 9 < 9 := Nat.mod_lt _ (by norm_num)
  interval_cases r <;> norm_num at key ⊢ <;> constructor <;> intro hh <;> omega

/-- `v₂` form. -/
theorem bridge_v2 (c : ℕ) :
    ((3 * c + 1) / 2 ^ padicValNat 2 (3 * c + 1)) % 9 = 1 ↔
      padicValNat 2 (3 * c + 1) % 6 = 2 * (c % 3) := by
  have hne : 3 * c + 1 ≠ 0 := by omega
  have hd : 2 ^ padicValNat 2 (3 * c + 1) ∣ 3 * c + 1 :=
    (padicValNat_dvd_iff_le hne).mpr (le_of_eq (by first | rfl | simp [padicValNat] | exact (padicValNat_def' (by norm_num) (by omega)).symm))
  exact bridge c _ _ (Nat.mul_div_cancel' hd).symm

/-- In particular the valuation must be even. -/
theorem even_of_lands (c e m : ℕ) (h : 3 * c + 1 = 2 ^ e * m) (hm : m % 9 = 1) :
    e % 2 = 0 := by
  have := (bridge c e m h).mp hm
  omega

end CollatzConjecture.Mod9Bridge
