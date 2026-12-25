import Mathlib

/-!
# Two-level cycles: rank coordinates for `gcd(S,K) = 1` (part 29, §1)

Rank of the travel index `i` is `r i = i S mod K`. With `b i = ⌊(i+1)S/K⌋ - ⌊iS/K⌋`:
* `gap_eq`: `b i = ⌊(r i + S)/K⌋`, the gap is a function of the rank (the note's `b(j)`);
* `rank_succ`: `r (i+1) = (r i + S) mod K`, i.e. one travel step is `T j = (j + S) mod K`;
* `rank_inj`: for `gcd(S,K) = 1`, `r` is injective on `[0, K)`;
* `rank_neighbor`: if `u S ≡ 1 [MOD K]` then `r (i + u) = (r i + 1) mod K`, so the rank shift
  `A` of the note is the travel shift by `u = S⁻¹ mod K`.
Together with `2^(b i) Y (i+1) = 3 Y i + F i` this is the rank recurrence `A^S Y = 3Y + F` read at
the travel index (n-87a4d9ef0f, §1; checked in n-6e854c492b).
-/

namespace CollatzConjecture.TwoLevelRank

theorem gap_eq {K : ℕ} (hK : 0 < K) (S i : ℕ) :
    (i + 1) * S / K - i * S / K = (i * S % K + S) / K := by
  have e : (i + 1) * S = i * S % K + S + K * (i * S / K) := by
    have := Nat.mod_add_div (i * S) K; rw [add_mul, one_mul]; omega
  rw [e, Nat.add_mul_div_left _ _ hK, Nat.add_sub_cancel]

theorem rank_succ (K S i : ℕ) : (i + 1) * S % K = (i * S % K + S) % K := by
  rw [add_mul, one_mul, Nat.mod_add_mod]

theorem rank_inj {K S : ℕ} (hg : Nat.Coprime S K) {i i' : ℕ} (hi : i < K) (hi' : i' < K)
    (h : i * S % K = i' * S % K) : i = i' := by
  have hm : i * S ≡ i' * S [MOD K] := h
  have h2 : i % K = i' % K := Nat.ModEq.cancel_right_of_coprime hg.symm hm
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h2

theorem rank_neighbor {K S u : ℕ} (hu : u * S % K = 1 % K) (i : ℕ) :
    (i + u) * S % K = (i * S % K + 1) % K := by
  rw [add_mul, Nat.add_mod (i * S) (u * S) K, hu, Nat.add_mod_mod]

end CollatzConjecture.TwoLevelRank
