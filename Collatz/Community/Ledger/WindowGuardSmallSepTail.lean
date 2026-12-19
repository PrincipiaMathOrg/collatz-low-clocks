import Collatz.Ledger.SignedShortcutClock

/-!
# Period-16 tail stability of the centre residues `c_k = T^k 7570`

The shortcut orbit of `7570` reaches `1` at step `86` and then alternates `1, 2`.
Hence for every `k ≥ 86` (in particular `k ≥ 300`):
* `tail_state` : `T^[k+16] 7570 = T^[k] 7570`,
* `tail_odd`   : `o_{k+16} = o_k + 8` (`shortcutOddCount`),
* `tail_pow`   : `3^{o_{k+16}} ≡ 3^{o_k} (mod 288)` (since `o_k ≥ 2` and `3^{m+10} ≡ 3^{m+2}`),
* `tail_mod_mul` : both residues are unchanged by any shift `k ↦ k + 16 j`.
So the residue pair `(c_k mod 288, 3^{o_k} mod 288)` for `k ≥ 86` is determined by `k mod 16`
on the window `86 ≤ k < 102`, and a finite census over `k < 102` covers all `k`.
-/

namespace CollatzConjecture.WindowGuardSmallSepTail

open Function

theorem hit_one : shortcutStep^[86] 7570 = 1 := by decide +kernel

theorem cyc (n : ℕ) : shortcutStep^[86 + 2 * n] 7570 = 1 := by
  induction n with
  | zero => exact hit_one
  | succ n ih =>
    rw [show 86 + 2 * (n + 1) = 2 + (86 + 2 * n) by ring, iterate_add_apply, ih]
    decide

theorem mem12 (k : ℕ) (hk : 86 ≤ k) :
    shortcutStep^[k] 7570 = 1 ∨ shortcutStep^[k] 7570 = 2 := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n, k = 86 + 2 * n ∨ k = 1 + (86 + 2 * n) :=
    ⟨(k - 86) / 2, by omega⟩
  · exact Or.inl (cyc n)
  · right
    rw [iterate_add_apply, cyc n]
    decide

theorem tail_state (k : ℕ) (hk : 86 ≤ k) :
    shortcutStep^[k + 16] 7570 = shortcutStep^[k] 7570 := by
  rw [add_comm, iterate_add_apply]
  rcases mem12 k hk with h | h <;> rw [h] <;> decide

theorem tail_odd (k : ℕ) (hk : 86 ≤ k) :
    shortcutOddCount (k + 16) 7570 = shortcutOddCount k 7570 + 8 := by
  rw [shortcutOddCount_add]
  have h1 : shortcutOddCount 16 1 = 8 := by decide
  have h2 : shortcutOddCount 16 2 = 8 := by decide
  rcases mem12 k hk with h | h <;> rw [h] <;> omega

theorem odd_ge (k : ℕ) (hk : 86 ≤ k) : 2 ≤ shortcutOddCount k 7570 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 86 + j := ⟨k - 86, by omega⟩
  rw [shortcutOddCount_add]
  have h86 : 2 ≤ shortcutOddCount 86 7570 := by decide +kernel
  omega

theorem pow_shift (m : ℕ) : 3 ^ (m + 2 + 8) % 288 = 3 ^ (m + 2) % 288 := by
  rw [show 3 ^ (m + 2 + 8) = 3 ^ (m + 2) + 288 * (205 * 3 ^ m) by ring,
    Nat.add_mul_mod_self_left]

theorem tail_pow (k : ℕ) (hk : 86 ≤ k) :
    3 ^ shortcutOddCount (k + 16) 7570 % 288 = 3 ^ shortcutOddCount k 7570 % 288 := by
  rw [tail_odd k hk]
  obtain ⟨m, hm⟩ : ∃ m, shortcutOddCount k 7570 = m + 2 :=
    ⟨_, (Nat.sub_add_cancel (odd_ge k hk)).symm⟩
  rw [hm, pow_shift]

theorem tail_mod_mul (k j : ℕ) (hk : 86 ≤ k) :
    shortcutStep^[k + 16 * j] 7570 % 288 = shortcutStep^[k] 7570 % 288 ∧
      3 ^ shortcutOddCount (k + 16 * j) 7570 % 288 = 3 ^ shortcutOddCount k 7570 % 288 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := tail_state (k + 16 * j) (by omega)
    have h2 := tail_pow (k + 16 * j) (by omega)
    rw [show k + 16 * (j + 1) = k + 16 * j + 16 by ring, h, h2]
    exact ih

/-- the requested form, `k ≥ 300` -/
theorem tail_300 (k : ℕ) (hk : 300 ≤ k) :
    shortcutStep^[k + 16] 7570 % 288 = shortcutStep^[k] 7570 % 288 ∧
      3 ^ shortcutOddCount (k + 16) 7570 % 288 = 3 ^ shortcutOddCount k 7570 % 288 :=
  ⟨by rw [tail_state k (by omega)], tail_pow k (by omega)⟩

end CollatzConjecture.WindowGuardSmallSepTail
