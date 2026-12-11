import Mathlib

/-!
# One-block mixed receiver: size obstruction (integer form)

Integer form of Theorem 1 of the findings note "Size obstruction: the one-block mixed
receiver ..." (findings page 274, note n-81c67229b3); statement as delegated in Lean part
lean-f7a22fb3e3e3. If an inverse block satisfies
`2^k * (3^n * m - 1) + 1 = 3^j * w` and its price fits under the crest
(`d * (2^j * w) ≤ c * (2^n * m) < d * (3^n * m - 1)`), then `3^n ∣ 2^k - 1`,
`d * 2^j ≤ c * (2^n * m)`, and `d * (2^(k-1) * 3^n * 2^j) < c * (3^j * 2^n)`.
-/

namespace Collatz.Community.Ledger

theorem oneBlockMixedReceiver_sizeObstruction (n m k j w c d : ℕ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 0 < k) (hd : 0 < d)
    (hS : 2 ^ k * (3 ^ n * m - 1) + 1 = 3 ^ j * w)
    (hprice : d * (2 ^ j * w) ≤ c * (2 ^ n * m))
    (hcrest : c * (2 ^ n * m) < d * (3 ^ n * m - 1)) :
    3 ^ n ∣ 2 ^ k - 1 ∧ d * 2 ^ j ≤ c * (2 ^ n * m) ∧
      d * (2 ^ (k - 1) * 3 ^ n * 2 ^ j) < c * (3 ^ j * 2 ^ n) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  rw [pow_succ] at hS
  have hR : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
  have h3 : 3 ≤ 3 ^ n := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2j : 0 < 2 ^ j := by positivity
  have hA : 3 ≤ 3 ^ n * m := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s, 3 ^ n * m = s + 1 := ⟨3 ^ n * m - 1, by omega⟩
  have hs' : 3 ^ n * m - 1 = s := by omega
  have hs2 : 2 ≤ s := by omega
  rw [hs'] at hS hcrest
  -- the additive form of hS
  have hadd : 3 ^ j * w + (2 ^ k' * 2 - 1) = 2 ^ k' * 2 * 3 ^ n * m := by
    obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ k' * 2 = Q + 1 := ⟨2 ^ k' * 2 - 1, by omega⟩
    rw [hQ, Nat.add_sub_cancel]
    rw [hQ] at hS
    have e : (Q + 1) * 3 ^ n * m = (Q + 1) * (s + 1) := by rw [mul_assoc, hs]
    rw [e]
    linarith
  have ht1 : 3 ^ (min j n) ∣ 3 ^ j * w :=
    Dvd.dvd.mul_right (pow_dvd_pow 3 (min_le_left j n)) w
  have ht2 : 3 ^ (min j n) ∣ 2 ^ k' * 2 * 3 ^ n * m :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow 3 (min_le_right j n)) _) m
  rw [← hadd] at ht2
  have ht : 3 ^ (min j n) ∣ 2 ^ k' * 2 - 1 := (Nat.dvd_add_right ht1).mp ht2
  have hw : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, mul_zero] at hS
      exact absurd hS (Nat.succ_ne_zero _)
    · exact h
  have hlt : 2 ^ j * w < s := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hprice hcrest)
  have hws : w < s := lt_of_le_of_lt (Nat.le_mul_of_pos_left w h2j) hlt
  have hpow : 2 ^ k' * 2 < 3 ^ j := by
    by_contra hc
    push_neg at hc
    have e1 : 3 ^ j * w ≤ 2 ^ k' * 2 * w := Nat.mul_le_mul_right w hc
    have e2 : 2 ^ k' * 2 * w < 2 ^ k' * 2 * s :=
      Nat.mul_lt_mul_of_pos_left hws (by positivity)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total n j with h | h
    · rwa [min_eq_right h] at ht
    · exfalso
      rw [min_eq_left h] at ht
      have := Nat.le_of_dvd (by omega) ht
      omega
  · calc d * 2 ^ j ≤ d * (2 ^ j * w) :=
          Nat.mul_le_mul_left d (Nat.le_mul_of_pos_right _ hw)
      _ ≤ c * (2 ^ n * m) := hprice
  · apply Nat.lt_of_mul_lt_mul_left (a := m)
    have hk2 : 2 ^ k' * 2 ≤ 2 ^ k' * s := Nat.mul_le_mul_left _ hs2
    have key : 2 ^ k' * (3 ^ n * m) < 3 ^ j * w := by
      rw [hs]
      linarith
    have hp3 : d * (2 ^ j * w) * 3 ^ j ≤ c * (2 ^ n * m) * 3 ^ j :=
      Nat.mul_le_mul_right _ hprice
    have hd2 : 0 < d * 2 ^ j := by positivity
    have := Nat.mul_lt_mul_of_pos_left key hd2
    linarith

end Collatz.Community.Ledger
