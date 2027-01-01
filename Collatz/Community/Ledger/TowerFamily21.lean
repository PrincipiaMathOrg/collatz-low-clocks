import Mathlib
import Collatz.Community.Ledger.TowerLowerArm
import Collatz.Community.Ledger.UnequalClockNonempty

/-!
# The δ = 21 Step family is nonempty at every height h ≥ 82, in every ternary cylinder

By CRT there is `w > 0` with `2^h w ≡ 17 + 243 k₀ (mod 3^(s+5))` and
`3^(h-19) w ≡ 491007206725627 (mod 2^50)` (`exists_w21`). Then `k = (2^h w - 17)/243` satisfies
`k ≡ k₀ (mod 3^s)` and `TowerLowerArm.step21_82` gives the agreement step at `B = 10 + 144k`
(`family21`): for every height `h ≥ 82` and every ternary cylinder there is a (2;1,4) parent of
tower height `h` on which `P B ↔ P (9B - 1)` holds for every shortcut-invariant `P` agreeing
with `P 1` below `B`.
-/

namespace CollatzConjecture.TowerFamily21

open CollatzConjecture.UnequalClockNonempty

theorem exists_w21 (h s k0 : ℕ) :
    ∃ w, 0 < w ∧ 2 ^ h * w % 3 ^ (s + 5) = (17 + 243 * k0) % 3 ^ (s + 5) ∧
      3 ^ (h - 19) * w % 2 ^ 50 = 491007206725627 := by
  have hQ : 1 < 3 ^ (s + 5) := Nat.one_lt_pow (by omega) (by norm_num)
  obtain ⟨m1, hm1⟩ := inv_exists
    (Nat.Coprime.pow h (s + 5) (by norm_num : Nat.Coprime 2 3)) hQ
  have hP : 1 < 2 ^ 50 := by norm_num
  obtain ⟨m2, hm2⟩ := inv_exists
    (Nat.Coprime.pow (h - 19) 50 (by norm_num : Nat.Coprime 3 2)) hP
  let c := Nat.chineseRemainder (Nat.Coprime.pow (s + 5) 50 (by norm_num : Nat.Coprime 3 2))
    ((17 + 243 * k0) * m1) (491007206725627 * m2)
  refine ⟨c.1 + 3 ^ (s + 5) * 2 ^ 50, by positivity, ?_, ?_⟩
  · have hc : (c.1 + 3 ^ (s + 5) * 2 ^ 50) % 3 ^ (s + 5) =
        ((17 + 243 * k0) * m1) % 3 ^ (s + 5) := by
      rw [Nat.add_mul_mod_self_left]; exact c.2.1
    have h1 : 2 ^ h * (c.1 + 3 ^ (s + 5) * 2 ^ 50) ≡ 2 ^ h * ((17 + 243 * k0) * m1)
        [MOD 3 ^ (s + 5)] := Nat.ModEq.mul_left _ hc
    unfold Nat.ModEq at h1
    rw [h1, show 2 ^ h * ((17 + 243 * k0) * m1) = (17 + 243 * k0) * (2 ^ h * m1) by ring,
      Nat.mul_mod, hm1, mul_one, Nat.mod_mod]
  · have hc : (c.1 + 3 ^ (s + 5) * 2 ^ 50) % 2 ^ 50 = (491007206725627 * m2) % 2 ^ 50 := by
      rw [show 3 ^ (s + 5) * 2 ^ 50 = 2 ^ 50 * 3 ^ (s + 5) by ring, Nat.add_mul_mod_self_left]
      exact c.2.2
    have h1 : 3 ^ (h - 19) * (c.1 + 3 ^ (s + 5) * 2 ^ 50) ≡ 3 ^ (h - 19) * (491007206725627 * m2)
        [MOD 2 ^ 50] := Nat.ModEq.mul_left _ hc
    unfold Nat.ModEq at h1
    rw [h1, show 3 ^ (h - 19) * (491007206725627 * m2) =
        491007206725627 * (3 ^ (h - 19) * m2) by ring,
      Nat.mul_mod, hm2, mul_one, Nat.mod_mod]
    norm_num

/-- **Step at every height `h ≥ 82`, in every ternary cylinder.** -/
theorem family21 (h s k0 : ℕ) (hh : 82 ≤ h) :
    ∃ k w, k % 3 ^ s = k0 % 3 ^ s ∧ 0 < w ∧ 2 ^ h * w = 17 + 243 * k ∧
      196609 * shortcutStep^[h + 4] (10 + 144 * k) ≤ 10 + 144 * k ∧
      196609 * (2 ^ (h - 19) * w - 1) ≤ 10 + 144 * k ∧
      ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
        (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) := by
  obtain ⟨w, hw, hcyl, h2⟩ := exists_w21 h s k0
  have hsplit : 3 ^ (s + 5) = 243 * 3 ^ s := by rw [pow_add]; ring
  rw [hsplit] at hcyl
  have h243 : 2 ^ h * w % 243 = 17 := by
    have := congrArg (· % 243) hcyl
    simp only [Nat.mod_mod_of_dvd _ (Dvd.intro (3 ^ s) rfl)] at this
    omega
  have hk : 2 ^ h * w = 17 + 243 * ((2 ^ h * w) / 243) := by omega
  have hkmod : (2 ^ h * w) / 243 % 3 ^ s = k0 % 3 ^ s := by
    have e1 : (17 + 243 * ((2 ^ h * w) / 243)) % (243 * 3 ^ s) =
        (17 + 243 * k0) % (243 * 3 ^ s) := by
      rw [← hk]; exact hcyl
    have e2 : 243 * ((2 ^ h * w) / 243) ≡ 243 * k0 [MOD 243 * 3 ^ s] :=
      Nat.ModEq.add_left_cancel' 17 e1
    exact Nat.ModEq.mul_left_cancel' (by norm_num) e2
  have hpos : 1 ≤ 3 ^ (h - 19) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hr : (3 ^ (h - 19) * w - 1) % 2 ^ 50 = 491007206725626 := by
    rw [show (2 : ℕ) ^ 50 = 1125899906842624 by norm_num] at h2 ⊢
    omega
  obtain ⟨low, cash, -, Q⟩ := TowerLowerArm.step_sibling82 hh hw hk (by omega) (le_refl 21)
    (by omega) (TowerPairStep21.absorbed_class_sibling (δ := 21) hw (by omega) hr
      TowerPairStep21.cert21)
  exact ⟨_, w, hkmod, hw, hk, low, cash, Q⟩

end CollatzConjecture.TowerFamily21
