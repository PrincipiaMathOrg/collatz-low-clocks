import Mathlib
import Collatz.Community.Ledger.HPeelRecurrence

/-!
# The thinking-n peel tower is prime to 3 above index 0

Tower (as in `PeelBack.peel_back_step`): `2^v * b d + 1 = 3^d`,
`2^h * b (d-1) + b d = 3^(d-1)`, and `b (j+1) + 3^j = 2^(g (j+1)) * b j` for `j + 1 < d`.

`three_ndvd_top` discharges the top hypothesis of the landed
`HPeelRecurrence.nonmult3_of_top`, so `3 ∤ b i` for all `1 ≤ i ≤ d`
(`three_ndvd_tower`). Hence the first gap's parity is fixed by `b 0 mod 3`
(`g1_even_of_tower`, `g1_odd_of_tower`), with no `3 ∤ b1` hypothesis
as in `G2NineCandidateArithmetic`.
-/

namespace CollatzConjecture.PeelThreeUnit

open Collatz.Community.Ledger.HPeelRecurrence

/-- The two top entries of the tower are prime to 3. -/
theorem three_ndvd_top {d v h bd bt : ℕ} (hd : 2 ≤ d)
    (h1 : 2 ^ v * bd + 1 = 3 ^ d) (h2 : 2 ^ h * bt + bd = 3 ^ (d - 1)) :
    ¬ 3 ∣ bd ∧ ¬ 3 ∣ bt := by
  have hd3 : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
  have hd3' : 3 ∣ 3 ^ (d - 1) := dvd_pow_self 3 (by omega)
  have hbd : ¬ 3 ∣ bd := by
    intro h3
    have : 3 ∣ 2 ^ v * bd + 1 := h1 ▸ hd3
    have h' : 3 ∣ 2 ^ v * bd := dvd_mul_of_dvd_right h3 _
    omega
  refine ⟨hbd, fun h3 => hbd ?_⟩
  have : 3 ∣ 2 ^ h * bt + bd := h2 ▸ hd3'
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h3 _)).mp this

/-- Whole tower: every `b i` with `1 ≤ i ≤ d` is prime to 3. -/
theorem three_ndvd_tower (b g : ℕ → ℕ) (d v h : ℕ) (hd : 2 ≤ d)
    (h1 : 2 ^ v * b d + 1 = 3 ^ d) (h2 : 2 ^ h * b (d - 1) + b d = 3 ^ (d - 1))
    (hpeel : ∀ j, j + 1 < d → b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j) :
    ∀ i, 1 ≤ i → i ≤ d → ¬ 3 ∣ b i := by
  intro i hi hid
  obtain ⟨htd, htt⟩ := three_ndvd_top hd h1 h2
  rcases Nat.lt_or_ge i d with hlt | hge
  · exact nonmult3_of_top (d := d - 1) (fun j hj => hpeel j (by omega)) htt i hi (by omega)
  · have : i = d := by omega
    subst this; exact htd

/-- On the tower, `b0 ≡ 2 (mod 3)` forces the first gap `g 1` to be even. -/
theorem g1_even_of_tower (b g : ℕ → ℕ) (d v h : ℕ) (hd : 3 ≤ d)
    (h1 : 2 ^ v * b d + 1 = 3 ^ d) (h2 : 2 ^ h * b (d - 1) + b d = 3 ^ (d - 1))
    (hpeel : ∀ j, j + 1 < d → b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j)
    (hb0 : b 0 % 3 = 2) : Even (g 1) := by
  have hb1 : ¬ 3 ∣ b 1 := three_ndvd_tower b g d v h (by omega) h1 h2 hpeel 1 le_rfl (by omega)
  have hs := hpeel 0 (by omega)
  simp only [pow_zero, zero_add] at hs
  by_contra hne
  apply hb1
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hne
  rw [hk] at hs
  have h4 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have he : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [he] at hs
  have hm : (2 * 4 ^ k * b 0) % 3 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod 2, h4, hb0]
  omega

/-- On the tower, `b0 ≡ 1 (mod 3)` forces the first gap `g 1` to be odd. -/
theorem g1_odd_of_tower (b g : ℕ → ℕ) (d v h : ℕ) (hd : 3 ≤ d)
    (h1 : 2 ^ v * b d + 1 = 3 ^ d) (h2 : 2 ^ h * b (d - 1) + b d = 3 ^ (d - 1))
    (hpeel : ∀ j, j + 1 < d → b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j)
    (hb0 : b 0 % 3 = 1) : Odd (g 1) := by
  have hb1 : ¬ 3 ∣ b 1 := three_ndvd_tower b g d v h (by omega) h1 h2 hpeel 1 le_rfl (by omega)
  have hs := hpeel 0 (by omega)
  simp only [pow_zero, zero_add] at hs
  by_contra hno
  apply hb1
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hno
  rw [hk, ← two_mul] at hs
  have h4 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have he : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  rw [he] at hs
  have hm : (4 ^ k * b 0) % 3 = 1 := by
    rw [Nat.mul_mod, h4, hb0]
  omega

end CollatzConjecture.PeelThreeUnit
