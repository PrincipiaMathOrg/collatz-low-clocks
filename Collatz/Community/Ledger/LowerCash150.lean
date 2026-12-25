import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-!
# The lower cash check `196609 · T^150 B ≤ B` (n-7cad5eafd9)

For `2^230 ∣ 17 + 243 k` and `B = 10 + 144 k`, the shortcut orbit of `B` falls below `B / 196609`
within 150 steps: `196609 * shortcutStep^[150] B ≤ B`. This is the lower small-value contact used
together with `UpperTowerBypass50.upper_tower_bypass` in n-9c680c7521.

Proof. `k ≡ K (mod 2^230)` for the literal `K = -17 / 243 mod 2^230`, so
`B = r + 2^150 · (144 · 2^80 · j)` with `r = 10 + 144 K`. By the affine shift
`shortcutIterate_add_two_pow_mul`, `T^150 B = T^150 r + 3^75 · 144 · 2^80 · j`; the base value
`T^150 r` and the odd count `75` are kernel evaluations, and `196609 · T^150 r ≤ r`,
`196609 · 3^75 ≤ 2^150` finish it.
-/

namespace CollatzConjecture.LowerCash150

open CollatzConjecture

/-- The least residue `K` with `2^230 ∣ 17 + 243 K`. -/
def K : ℕ := 1547922534568254018169523434132090070611462711865374762371841852662805

theorem K_dvd : 2 ^ 230 ∣ 17 + 243 * K := ⟨218, by norm_num [K]⟩

theorem tail : shortcutStep^[150]
    222900844977828578616411374515020970168050630508613965781545226783443930
      = 94996251629036349063501978476689382749620602991858997115486210 := by decide +kernel

theorem odd : shortcutOddCount 150
    222900844977828578616411374515020970168050630508613965781545226783443930 = 75 := by
  decide +kernel

theorem k_mod {k : ℕ} (hk : 2 ^ 230 ∣ 17 + 243 * k) : k % 2 ^ 230 = K := by
  have h1 : 17 + 243 * k ≡ 17 + 243 * K [MOD 2 ^ 230] :=
    (Nat.modEq_zero_iff_dvd.mpr hk).trans (Nat.modEq_zero_iff_dvd.mpr K_dvd).symm
  have h2 : 243 * k ≡ 243 * K [MOD 2 ^ 230] := Nat.ModEq.add_left_cancel' 17 h1
  have h3 : k ≡ K [MOD 2 ^ 230] := Nat.ModEq.cancel_left_of_coprime (by norm_num) h2
  exact Eq.trans h3 (Nat.mod_eq_of_lt (by norm_num [K]))

/-- **Lower cash**: `196609 · T^150 B ≤ B` for `B = 10 + 144 k`, `2^230 ∣ 17 + 243 k`. -/
theorem lower_cash {k : ℕ} (hk : 2 ^ 230 ∣ 17 + 243 * k) :
    196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = K + 2 ^ 230 * j := by
    refine ⟨k / 2 ^ 230, ?_⟩
    have := Nat.mod_add_div k (2 ^ 230)
    rw [k_mod hk] at this
    exact this.symm
  have e : 10 + 144 * (K + 2 ^ 230 * j)
      = 222900844977828578616411374515020970168050630508613965781545226783443930
        + 2 ^ 150 * (144 * 2 ^ 80 * j) := by
    simp only [K]; ring
  rw [e, shortcutIterate_add_two_pow_mul, tail, odd, mul_add]
  apply Nat.add_le_add (by norm_num)
  calc 196609 * (3 ^ 75 * (144 * 2 ^ 80 * j)) = (196609 * 3 ^ 75 * (144 * 2 ^ 80)) * j := by ring
    _ ≤ (2 ^ 150 * (144 * 2 ^ 80)) * j := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ 150 * (144 * 2 ^ 80 * j) := by ring

end CollatzConjecture.LowerCash150
