import Collatz.Community.Ledger.PairedOddThird

/-!
# The lag pair of `PairedOddThird.third` is itself a receiver

Take 3t + 1 = 2^(k+3) w with w odd (the shell of index k+3 around -1/3). The hypothesis of
`PairedOddThird.third` compares the orbits of 3^(k+4) w - 1 and x = 3^(k+2) w - 1, that is the
pair (x, 9x+8) with x even. Two steps later it is the opposite-pair shape itself:

* `lag_two`: for even x, T^2 (9x+8) = 9 T^2 x + 2;
* `nine_arm`: the arm 9t+2 reaches 9u+2 at clock k+5, where u = T^2 (3^(k+2) w - 1);
* `lag_receiver`: so u pays t (`PairedHalvingOne.Paid`, same orientation) as soon as the orbit
  of u meets the arm t strictly earlier, above 2. The arm 9t+2 is free, k+5 clocks ahead.

This is the second growing-clock family at -1/3. In `third` the arm t is free and the arm 9t+2
needs a meeting; here the roles are exchanged.
-/

namespace CollatzConjecture.PairedOddThirdLag

open Function PairedHalvingOne

/-- For even x the pair (x, 9x+8) becomes (u, 9u+2) after two steps on both sides. -/
theorem lag_two (x : ℕ) (hx : x % 2 = 0) :
    shortcutStep^[2] (9 * x + 8) = 9 * shortcutStep^[2] x + 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, x = 2 * c := ⟨x / 2, by omega⟩
  rcases Nat.even_or_odd' c with ⟨d, rfl | rfl⟩
  · show shortcutStep (shortcutStep (9 * (2 * (2 * d)) + 8)) =
      9 * shortcutStep (shortcutStep (2 * (2 * d))) + 2
    rw [show 9 * (2 * (2 * d)) + 8 = 2 * (2 * (9 * d + 2)) by ring, shortcutStep_two_mul,
      shortcutStep_two_mul, shortcutStep_two_mul, shortcutStep_two_mul]
  · show shortcutStep (shortcutStep (9 * (2 * (2 * d + 1)) + 8)) =
      9 * shortcutStep (shortcutStep (2 * (2 * d + 1))) + 2
    rw [show 9 * (2 * (2 * d + 1)) + 8 = 2 * (2 * (9 * d + 6) + 1) by ring, shortcutStep_two_mul,
      shortcutStep_two_mul_add_one, shortcutStep_two_mul, shortcutStep_two_mul_add_one]
    ring

/-- The arm 9t+2 of a point of the shell 3t+1 = 2^(k+3) w reaches 9u+2 at clock k+5. -/
theorem nine_arm (k w t : ℕ) (ht : 3 * t + 1 = 2 ^ (k + 3) * w) (hw : w % 2 = 1) :
    shortcutStep^[k + 5] (9 * t + 2) = 9 * shortcutStep^[2] (3 ^ (k + 2) * w - 1) + 2 := by
  have p3 : 3 ^ (k + 2) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  have odd : (3 ^ (k + 2) * w) % 2 = 1 := by rw [Nat.mul_mod, p3, hw]
  have nt : shortcutStep^[k + 3] (9 * t + 2) = 3 ^ (k + 4) * w - 1 := by
    rw [show 9 * t + 2 = 2 ^ (k + 3) * (3 * w) - 1 by
          rw [show 2 ^ (k + 3) * (3 * w) = 3 * (2 ^ (k + 3) * w) by ring, ← ht]; omega,
      shortcutIterate_two_pow_mul_sub_one, show 3 ^ (k + 3) * (3 * w) = 3 ^ (k + 4) * w by ring]
  rw [show k + 5 = 2 + (k + 3) by ring, iterate_add_apply, nt,
    show 3 ^ (k + 4) * w - 1 = 9 * (3 ^ (k + 2) * w - 1) + 8 by
      rw [show 3 ^ (k + 4) * w = 9 * (3 ^ (k + 2) * w) by ring]; omega]
  exact lag_two _ (by omega)

/-- **The lag pair as a receiver.** With u = T^2 (3^(k+2) w - 1), a meeting of the arm t with
the orbit of u, strictly later on the arm t and above 2, pays t. -/
theorem lag_receiver (k w t s₁ s₂ : ℕ) (ht : 3 * t + 1 = 2 ^ (k + 3) * w) (hw : w % 2 = 1)
    (meet : shortcutStep^[s₁] t = shortcutStep^[s₂] (shortcutStep^[2] (3 ^ (k + 2) * w - 1)))
    (lag : s₂ < s₁) (high : 2 < shortcutStep^[s₁] t) : Paid t := by
  have h0 : shortcutStep 0 = 0 := by simpa using shortcutStep_two_mul 0
  have u0 : 0 < shortcutStep^[2] (3 ^ (k + 2) * w - 1) := by
    rcases Nat.eq_zero_or_pos (shortcutStep^[2] (3 ^ (k + 2) * w - 1)) with h | h
    · exfalso
      rw [h, iterate_fixed h0] at meet
      omega
    · exact h
  have e := nine_arm k w t ht hw
  refine ⟨_, u0, Or.inl ⟨⟨s₁, s₂, lag, meet, high⟩, ⟨k + 5, 0, by omega, ?_, ?_⟩⟩⟩
  · rw [e, iterate_zero_apply]
  · rw [e]; omega

#print axioms lag_two
#print axioms nine_arm
#print axioms lag_receiver

end CollatzConjecture.PairedOddThirdLag
