import Mathlib

/-!
# Protected family by CRT (MixedDescent `remaining_mergers`)

For every `k` there are `n, t` with `n + 1 = 2^(k+1) t`, `3^(k+1) ∣ n` and `3^k t ≡ 1 (mod 4)`:
take `t ≡ (2^(k+1))⁻¹ (mod 3^(k+1))` and `t ≡ 3^k (mod 4)` (so `3^k t ≡ 9^k ≡ 1`), by CRT.
-/

namespace CollatzConjecture.ProtectedFamilyCRT

theorem protected_family (k : ℕ) :
    ∃ n t : ℕ, n + 1 = 2 ^ (k + 1) * t ∧ 3 ^ (k + 1) ∣ n ∧ 3 ^ k * t % 4 = 1 := by
  have hM : 1 < 3 ^ (k + 1) := Nat.one_lt_pow (Nat.succ_ne_zero k) (by norm_num)
  have hcop : Nat.Coprime (2 ^ (k + 1)) (3 ^ (k + 1)) :=
    Nat.Coprime.pow (k + 1) (k + 1) (by norm_num)
  have hφ : 0 < Nat.totient (3 ^ (k + 1)) := by
    first
      | exact Nat.totient_pos.mpr (by positivity)
      | exact Nat.totient_pos (by positivity)
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ (k + 1) * a % 3 ^ (k + 1) = 1 := by
    refine ⟨(2 ^ (k + 1)) ^ (Nat.totient (3 ^ (k + 1)) - 1), ?_⟩
    have he := Nat.ModEq.pow_totient hcop
    unfold Nat.ModEq at he
    rw [← pow_succ', Nat.sub_add_cancel hφ, he, Nat.mod_eq_of_lt hM]
  obtain ⟨t, ht1, ht2⟩ :=
    Nat.chineseRemainder (Nat.Coprime.pow_left (k + 1) (by norm_num : Nat.Coprime 3 4)) a (3 ^ k)
  have h1 : 2 ^ (k + 1) * t % 3 ^ (k + 1) = 1 := by
    have := Nat.ModEq.mul_left (2 ^ (k + 1)) ht1
    unfold Nat.ModEq at this
    rw [this, ha]
  have hpos : 1 ≤ 2 ^ (k + 1) * t := by
    rcases Nat.eq_zero_or_pos (2 ^ (k + 1) * t) with h | h
    · rw [h, Nat.zero_mod] at h1
      exact absurd h1 (by norm_num)
    · exact h
  refine ⟨2 ^ (k + 1) * t - 1, t, by omega, ?_, ?_⟩
  · have hmod : 1 ≡ 2 ^ (k + 1) * t [MOD 3 ^ (k + 1)] := by
      unfold Nat.ModEq
      rw [h1, Nat.mod_eq_of_lt hM]
    exact (Nat.modEq_iff_dvd' hpos).mp hmod
  · unfold Nat.ModEq at ht2
    rw [Nat.mul_mod, ht2, ← Nat.mul_mod, ← mul_pow, Nat.pow_mod]
    norm_num

end CollatzConjecture.ProtectedFamilyCRT
