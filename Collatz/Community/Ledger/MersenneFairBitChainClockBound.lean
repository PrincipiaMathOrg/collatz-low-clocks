import Collatz.Community.Ledger.MersenneFairBitChainClock

/-!
# `3^d - 1 = 2^t·(odd)` with `2^t ≤ 4d`, and the mismatch clock bound `(t+1)·2^t ≤ 16 d²`

Elementary (no LTE import): `3^(2k) ≡ 1` and `3^(2k+1) ≡ 3 (mod 8)`, then
`3^(2k) - 1 = (3^k - 1)(3^k + 1)` with strong induction on `d`.
`mismatch_next_bound` combines this with `MersenneFairBitChain.mismatch_next`: from any state
at `d ≥ 1` some bit list of length `≤ t` is followed by a forced mismatch, where
`(t+1)·2^t ≤ 16 d²` (the note n-c1d3deb826's holding-time bound `Eτ ≤ 16 d²`).
-/

namespace CollatzConjecture
namespace MersenneFairBitChain

theorem three_pow_even_mod8 (k : ℕ) : (3 : ℤ) ^ (2 * k) % 8 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : (3 : ℤ) ^ (2 * (k + 1)) = 9 * 3 ^ (2 * k) := by ring
    rw [h]; omega

theorem three_pow_odd_mod8 (k : ℕ) : (3 : ℤ) ^ (2 * k + 1) % 8 = 3 := by
  have h : (3 : ℤ) ^ (2 * k + 1) = 3 * 3 ^ (2 * k) := by ring
  have := three_pow_even_mod8 k
  rw [h]; omega

theorem succ_le_two_pow (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ]; omega

private lemma odd_mul_odd {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  rw [Int.mul_emod, ha, hb]; norm_num

/-- `3^d - 1 = 2^t·u`, `u` odd, with `2^t ≤ 4d`, for every `d ≥ 1`. -/
theorem three_pow_sub_one_split : ∀ d : ℕ, 1 ≤ d →
    ∃ t : ℕ, ∃ u : ℤ, u % 2 = 1 ∧ (3 : ℤ) ^ d - 1 = 2 ^ t * u ∧ 2 ^ t ≤ 4 * d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
    · have hk : 1 ≤ k := by omega
      have hsplit : (3 : ℤ) ^ (2 * k) - 1 = (3 ^ k - 1) * (3 ^ k + 1) := by ring
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
      · obtain ⟨t, u, hu, he, hb⟩ := ih (2 * j) (by omega) hk
        have h8 := three_pow_even_mod8 j
        obtain ⟨v, hv1, hv2⟩ : ∃ v : ℤ, (3 : ℤ) ^ (2 * j) + 1 = 2 * v ∧ v % 2 = 1 :=
          ⟨((3 : ℤ) ^ (2 * j) + 1) / 2, by omega, by omega⟩
        refine ⟨t + 1, u * v, odd_mul_odd hu hv2, ?_, ?_⟩
        · rw [hsplit, he, hv1]; ring
        · rw [pow_succ]; omega
      · have h8 := three_pow_odd_mod8 j
        obtain ⟨a, ha1, ha2⟩ : ∃ a : ℤ, (3 : ℤ) ^ (2 * j + 1) - 1 = 2 * a ∧ a % 2 = 1 :=
          ⟨((3 : ℤ) ^ (2 * j + 1) - 1) / 2, by omega, by omega⟩
        obtain ⟨b, hb1, hb2⟩ : ∃ b : ℤ, (3 : ℤ) ^ (2 * j + 1) + 1 = 4 * b ∧ b % 2 = 1 :=
          ⟨((3 : ℤ) ^ (2 * j + 1) + 1) / 4, by omega, by omega⟩
        refine ⟨3, a * b, odd_mul_odd ha2 hb2, ?_, by norm_num; omega⟩
        rw [hsplit, ha1, hb1]; ring
    · have h8 := three_pow_odd_mod8 k
      exact ⟨1, ((3 : ℤ) ^ (2 * k + 1) - 1) / 2, by omega, by rw [pow_one]; omega,
        by rw [pow_one]; omega⟩

/-- The mismatch clock bound at `d ≥ 1`: some bit list of length `≤ t` is followed by a
mismatch whatever the next bit, with `(t+1)·2^t ≤ 16 d²`. -/
theorem mismatch_next_bound (d : ℕ) (z : ℤ) :
    ∃ t : ℕ, ∃ bs : List Bool, bs.length ≤ t ∧ (t + 1) * 2 ^ t ≤ 16 * (d + 1) ^ 2 ∧
      ∀ b : Bool, (run (d + 1, z) (bs ++ [b])).1 ≠ d + 1 := by
  obtain ⟨t, u, hu, he, hb⟩ := three_pow_sub_one_split (d + 1) (by omega)
  obtain ⟨bs, hl, hn⟩ := mismatch_next d t u he hu z
  refine ⟨t, bs, hl, ?_, hn⟩
  have h2 := succ_le_two_pow t
  calc (t + 1) * 2 ^ t ≤ (4 * (d + 1)) * (4 * (d + 1)) := Nat.mul_le_mul (by omega) hb
    _ = 16 * (d + 1) ^ 2 := by ring

end MersenneFairBitChain
end CollatzConjecture
