import Collatz.Ledger.ProtectedShortcutClocks

/-! Dyadic lifts of the signed minus-one and minus-five shadows cannot
create a new normalized comparison pair. -/

namespace CollatzConjecture

set_option maxRecDepth 10000 in
private theorem sameSignedDyadicFinite :
    ∀ i j : Fin 9, ∀ c : Fin 11,
      (c.val = 5 ∨ c.val = 7 ∨ c.val = 10) →
      (2 ^ j.val * c.val + 2) % 256 = (9 * 2 ^ i.val) % 256 →
      i.val = 0 ∧ j.val = 0 ∧ c.val = 7 := by decide

set_option maxRecDepth 10000 in
private theorem swappedSignedDyadicFinite :
    ∀ i j : Fin 9, ∀ c : Fin 11,
      (c.val = 5 ∨ c.val = 7 ∨ c.val = 10) →
      (2 ^ i.val + 2) % 256 ≠ (9 * (2 ^ j.val * c.val)) % 256 := by decide

private theorem twoPow_clampEight_mod256 (i : ℕ) :
    (2 ^ i : ℕ) ≡ 2 ^ min i 8 [MOD 256] := by
  by_cases hi : i ≤ 8
  · rw [min_eq_left hi]
  · have hd : (256 : ℕ) ∣ 2 ^ i := by
      change (2 : ℕ) ^ 8 ∣ 2 ^ i
      exact pow_dvd_pow 2 (by omega)
    unfold Nat.ModEq
    rw [min_eq_right (by omega), Nat.mod_eq_zero_of_dvd hd]
    decide

private theorem scaleNegResidue {x c : ℕ} (m : ℕ) (h : (x + c) % 256 = 0) :
    (m * x + m * c) % 256 = 0 := by
  have hm : x + c ≡ 0 [MOD 256] := by simpa [Nat.ModEq] using h
  simpa [Nat.ModEq, mul_add] using hm.mul_left m

/-- In the original order, an exact normalized pair of dyadic lifts
requires no lift and the signed phase minus seven. -/
theorem signedDyadicReturn_same {x y c i j : ℕ}
    (hc : c = 5 ∨ c = 7 ∨ c = 10)
    (hx : (x + 1) % 256 = 0) (hy : (y + c) % 256 = 0)
    (h : 2 ^ j * y = 9 * (2 ^ i * x) + 2) :
    i = 0 ∧ j = 0 ∧ c = 7 := by
  have hX : (9 * (2 ^ i * x) + 9 * 2 ^ i) % 256 = 0 := by
    simpa [mul_assoc] using scaleNegResidue (9 * 2 ^ i) hx
  have hY := scaleNegResidue (2 ^ j) hy
  rw [h] at hY
  have hr : (2 ^ j * c + 2) % 256 = (9 * 2 ^ i) % 256 := by omega
  have hL := ((twoPow_clampEight_mod256 j).mul_right c).add_right 2
  have hR := (twoPow_clampEight_mod256 i).mul_left 9
  have hr' : (2 ^ min j 8 * c + 2) % 256 = (9 * 2 ^ min i 8) % 256 :=
    hL.symm.trans ((show 2 ^ j * c + 2 ≡ 9 * 2 ^ i [MOD 256] from hr).trans hR)
  let I : Fin 9 := ⟨min i 8, by omega⟩
  let J : Fin 9 := ⟨min j 8, by omega⟩
  let C : Fin 11 := ⟨c, by rcases hc with h | h | h <;> omega⟩
  have hf := sameSignedDyadicFinite I J C hc hr'
  change min i 8 = 0 ∧ min j 8 = 0 ∧ c = 7 at hf
  omega

/-- The two lifted shadow states cannot form a normalized pair in the
swapped order, even with arbitrarily many extra halvings before reception. -/
theorem signedDyadicReturn_swapped {x y c i j : ℕ}
    (hc : c = 5 ∨ c = 7 ∨ c = 10)
    (hx : (x + 1) % 256 = 0) (hy : (y + c) % 256 = 0) :
    2 ^ i * x ≠ 9 * (2 ^ j * y) + 2 := by
  intro h
  have hX := scaleNegResidue (2 ^ i) hx
  have hY : (9 * (2 ^ j * y) + 9 * (2 ^ j * c)) % 256 = 0 := by
    simpa [mul_assoc] using scaleNegResidue (9 * 2 ^ j) hy
  rw [h] at hX
  have hr : (2 ^ i + 2) % 256 = (9 * (2 ^ j * c)) % 256 := by omega
  have hL := (twoPow_clampEight_mod256 i).add_right 2
  have hR := ((twoPow_clampEight_mod256 j).mul_right c).mul_left 9
  have hr' : (2 ^ min i 8 + 2) % 256 = (9 * (2 ^ min j 8 * c)) % 256 :=
    hL.symm.trans ((show 2 ^ i + 2 ≡ 9 * (2 ^ j * c) [MOD 256] from hr).trans hR)
  let I : Fin 9 := ⟨min i 8, by omega⟩
  let J : Fin 9 := ⟨min j 8, by omega⟩
  let C : Fin 11 := ⟨c, by rcases hc with h | h | h <;> omega⟩
  exact swappedSignedDyadicFinite I J C hc hr'

#print axioms signedDyadicReturn_same
#print axioms signedDyadicReturn_swapped

end CollatzConjecture
