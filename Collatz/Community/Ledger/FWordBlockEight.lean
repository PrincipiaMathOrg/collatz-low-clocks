import Collatz.Community.Ledger.FWordMerging

/-! The `t = 8` identity of n-11be9b619e, sec. 3: `A = 00000001` and `B = 01011100` have
`F = 381`, with 1 and 4 odd letters (`d = 3`). `A` is realized at grade `l` exactly when
`3^l ≡ 129 [MOD 256]`, i.e. `l ≡ 32 [MOD 64]` (`v₂(l) = 5`, the LTE instance). In that case
`B` is realized at `l + 3` and the two clearing states merge. -/

namespace CollatzConjecture.FWordBlockEight
open ParityCylinder FWordMerging

/-- `A = 00000001`. -/
def A : Fin 8 → Fin 2 := ![0, 0, 0, 0, 0, 0, 0, 1]
/-- `B = 01011100`. -/
def B : Fin 8 → Fin 2 := ![0, 1, 0, 1, 1, 1, 0, 0]

theorem F_A : F 8 A = 381 := by decide
theorem F_B : F 8 B = 381 := by decide
theorem ones_A : ones 8 A = 1 := by decide
theorem ones_B : ones 8 B = 4 := by decide

lemma pow_mod64 (l : ℕ) : 3 ^ l % 256 = 3 ^ (l % 64) % 256 := by
  conv_lhs => rw [← Nat.mod_add_div l 64, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (3 ^ 64)]
  norm_num

/-- LTE instance: `3^l ≡ 129 [MOD 256]` iff `l ≡ 32 [MOD 64]`. -/
theorem lte (l : ℕ) : 3 ^ l % 256 = 129 ↔ l % 64 = 32 := by
  rw [pow_mod64]
  have h := Nat.mod_lt l (by norm_num : 0 < 64)
  generalize l % 64 = r at h ⊢
  revert r
  decide

/-- `A` is realized at grade `l` iff `l ≡ 32 [MOD 64]`. -/
theorem realize_A {l x : ℕ} (hl : 1 ≤ l) (hx : 3 ^ l * (x + 1) ≡ 1 [MOD 2 ^ 8]) :
    parityCode 8 x = A ↔ l % 64 = 32 := by
  rw [realize A (by rw [ones_A]; exact hl) hx, F_A, ones_A, ← lte]
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [show (2 : ℕ) ^ 8 = 256 by norm_num, Nat.add_sub_cancel, pow_succ 3 m, Nat.dvd_iff_mod_eq_zero]
  generalize 3 ^ m = y
  omega

/-- At `l ≡ 32 [MOD 64]`, `A` at `l` and `B` at `l + 3` are realized and the states merge. -/
theorem merge_AB {K l x x' : ℕ} (h8 : 8 ≤ K) (hl : l % 64 = 32)
    (hx : 3 ^ l * (x + 1) ≡ 1 [MOD 2 ^ K]) (hx' : 3 ^ (l + 3) * (x' + 1) ≡ 1 [MOD 2 ^ K]) :
    parityCode 8 x = A ∧ parityCode 8 x' = B ∧
      shortcutStep^[8] x ≡ shortcutStep^[8] x' [MOD 2 ^ (K - 8)] := by
  have hA := (realize_A (by omega) (hx.of_dvd (pow_dvd_pow 2 h8))).mpr hl
  obtain ⟨hB, hm⟩ := state_merge A B (by rw [F_A, F_B]) (by rw [ones_A, ones_B])
    (by rw [ones_A]; omega) h8 hx hx' hA
  exact ⟨hA, hB, hm⟩

end CollatzConjecture.FWordBlockEight
