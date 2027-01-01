import Collatz.Ledger.MixedResiduesMore

/-!
# Family-2 delayed-conflict near miss: `T^34 c = T^34 (9c - 1) + 1`

For the shortcut map `T`, the residue `a = 777960138 (mod 2^34)` satisfies
`T^34 a = 649766` with slope `3^15` and `T^34 (9a - 1) = 649765` with slope `3^13`.
The two slopes agree after the factor `9`, so the two arms never meet but always differ
by exactly one (`near_miss`) along the whole class `a + 2^34 t`.

The family-2 inputs `c` with `3^15 c = -30472594 + 6348183458283520 · 2^E` and `E ≥ 34` all lie in
this class (`mod_of_scaled`), so they satisfy the near-miss identity (`family_two`).
-/

namespace CollatzConjecture.FamilyTwoNearMiss

theorem near_miss (t : ℕ) :
    shortcutStep^[34] (777960138 + 2 ^ 34 * t) =
      shortcutStep^[34] (9 * (777960138 + 2 ^ 34 * t) - 1) + 1 := by
  have h1 : shortcutStep^[34] 777960138 = 649766 := by decide +kernel
  have h2 : shortcutStep^[34] 7001641241 = 649765 := by decide +kernel
  have s1 : shortcutSlope 34 777960138 = 3 ^ 15 := by decide +kernel
  have s2 : shortcutSlope 34 7001641241 = 3 ^ 13 := by decide +kernel
  rw [show 9 * (777960138 + 2 ^ 34 * t) - 1 = 7001641241 + 2 ^ 34 * (9 * t) by
      rw [show 2 ^ 34 * (9 * t) = 9 * (2 ^ 34 * t) by ring]
      generalize 2 ^ 34 * t = X
      omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow, h1, h2, s1, s2]
  ring

theorem mod_of_scaled {c E : ℕ} (hE : 34 ≤ E)
    (hc : 14348907 * c + 30472594 = 6348183458283520 * 2 ^ E) :
    c % 2 ^ 34 = 777960138 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hE
  obtain ⟨k, hk⟩ : 2 ^ 34 ∣ 14348907 * c + 30472594 :=
    ⟨6348183458283520 * 2 ^ m, by rw [hc, pow_add]; ring⟩
  have key : c + 2 ^ 34 * (644972 * c + 1369719) =
      772221507 * (14348907 * c + 30472594) + 777960138 := by ring
  calc c % 2 ^ 34 = (c + 2 ^ 34 * (644972 * c + 1369719)) % 2 ^ 34 :=
        (Nat.add_mul_mod_self_left c _ _).symm
    _ = (777960138 + 2 ^ 34 * (772221507 * k)) % 2 ^ 34 := by
        rw [key, hk]; ring_nf
    _ = 777960138 := by rw [Nat.add_mul_mod_self_left]; norm_num

theorem family_two {c E : ℕ} (hE : 34 ≤ E)
    (hc : 14348907 * c + 30472594 = 6348183458283520 * 2 ^ E) :
    shortcutStep^[34] c = shortcutStep^[34] (9 * c - 1) + 1 := by
  have key := near_miss (c / 2 ^ 34)
  have e : 777960138 + 2 ^ 34 * (c / 2 ^ 34) = c := by
    have h := Nat.div_add_mod c (2 ^ 34)
    rw [mod_of_scaled hE hc, add_comm] at h
    exact h
  rwa [e] at key

end CollatzConjecture.FamilyTwoNearMiss
